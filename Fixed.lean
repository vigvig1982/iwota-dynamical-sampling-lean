import Localized
import Radial

open Set Filter Topology
open scoped InnerProductSpace lp
open Sampling.Columns Sampling.Localized Sampling.Scales Sampling.Radial
namespace Sampling.Fixed
noncomputable section

variable {H Y I : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem single {i : ℕ} {U : Finset ℕ} (c : ℕ → ℂ) (y : ℕ → Y)
    (h : ∀ p ∈ U, id p = i) :
    ∃ z : ℂ, ‖z‖ = Real.sqrt (mass U c) ∧ mix y U c = z • y i := by
  by_cases hi : i ∈ U
  · have e : U = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨h j, fun he => he.symm ▸ hi⟩
    exact ⟨c i,by simp [e,mass],by simp [mix,e]⟩
  have e : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => hi ((h j hj : j = i) ▸ hj)
  exact ⟨0,by simp [mass,e],by simp [mix,e]⟩

theorem individual (y : ℕ → Y) (b : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → ‖⟪y i,y j⟫_ℂ‖ ≤ b (offset i j)) :
    edge y id b := by
  intro i j U V c hu hv
  obtain ⟨u,h1,h2⟩ := single c y hu
  obtain ⟨v,k1,k2⟩ := single c y hv
  rw [h2,k2,inner_smul_right,inner_smul_left,norm_mul,norm_mul,RCLike.norm_conj,h1,k1,
    ← mul_assoc,mul_comm (Real.sqrt (mass V c))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total i j with hij|hji
  · exact h i j hij
  rw [norm_inner_symm,show offset i j = offset j i from Nat.add_comm _ _]
  exact h j i hji

def budget (t : I → ℝ) (s : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ i (S : Finset I), ∑ z ∈ S, s i * Real.exp (-2*s i*t z) ≤ D

theorem bounded {t : I → ℝ} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {D : ℝ}
    (e : ℕ → H) (v : I → H)
    (p : ∀ i z, ‖⟪v z,e i⟫_ℂ‖ = Real.sqrt (s i) * Real.exp (-(s i)*t z))
    (h : budget t s D) :
    ∃ y : ℕ → ℓ²(I,ℂ), Matches e v y ∧ ∀ i, ‖y i‖^2 ≤ D := by
  have b (i : ℕ) (S : Finset I) : ∑ z ∈ S, ‖⟪v z,e i⟫_ℂ‖^2 ≤ D := by
    apply le_trans _ (h i S)
    apply Finset.sum_le_sum
    intro z _
    rw [p i z,mul_pow,Real.sq_sqrt (hs i).le,pow_two,← Real.exp_add]
    exact le_of_eq (by ring_nf)
  obtain ⟨y,hy⟩ := build e v (fun j => summable_of_sum_le (fun _ => sq_nonneg _) (b j))
  refine ⟨y,hy,fun i => ?_⟩
  have pr : pattern t s y := fun j z => by rw [hy j z,p j z]
  have u := diag hs pr i
  exact u.tsum_eq.symm.trans_le (u.summable.tsum_le_of_sum_le (h i))

/-- The local tests use the measured coordinates, with arbitrary phases.
All late estimates follow from the diagonal bound and the radial ratios. -/
theorem width_iff [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (e : ℕ → H) (o : Orthonormal ℂ e) (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (v : I → H) (t : I → ℝ) (ht : ∀ z, 0 ≤ t z) (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (anti : Antitone s) {m : ℕ} (hm : 0 < m) (step : ∀ i, 2*s (i+m) ≤ s i)
    (p : ∀ i z, ‖⟪v z,e i⟫_ℂ‖ = Real.sqrt (s i) * Real.exp (-(s i)*t z)) :
    SumFrame (fun z x => ‖⟪v z,x⟫_ℂ‖^2) ↔
      ∃ D : ℝ, 0 ≤ D ∧ budget t s D ∧
      ∃ (N : ℕ) (a : ℝ), 0 < N ∧ Blocks.moment (envelope m D) < (N:ℝ)*a ∧
        ∀ k (S : Finset ℕ) (c : ℕ → ℂ), S ⊆ Finset.Ico k (k+N) →
          a * mass S c ≤ ∑' z, ‖⟪v z,mix e S c⟫_ℂ‖^2 := by
  constructor
  · intro fr
    obtain ⟨a,D,ha,hD,h⟩ := fr
    refine ⟨D,hD.le,?_,?_⟩
    · intro i S
      have b := ((h (e i)).1.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (h (e i)).2.2
      rw [o.1 i,one_pow,mul_one] at b
      apply le_trans _ b
      apply Finset.sum_le_sum
      intro z _
      rw [p i z,mul_pow,Real.sq_sqrt (hs i).le,pow_two,← Real.exp_add]
      exact le_of_eq (by ring_nf)
    let L := Blocks.moment (envelope m D)
    obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (L/a))
    have pos : 0 < N := by exact_mod_cast ((le_max_left _ _).trans_lt hN)
    refine ⟨N,a,pos,(div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hN),?_⟩
    intro k S c _
    rw [← show ‖mix e S c‖^2 = mass S c from coefficient_norm e o S c]
    exact (h _).2.1
  rintro ⟨D,hD,h,N,a,hn,g,test⟩
  obtain ⟨y,hy,b⟩ := bounded hs e v p h
  have pr : pattern t s y := fun j z => by rw [hy j z,p j z]
  apply to_frame o hd hy
  apply sufficient id (envelope m D) (nonneg hD m) (sums hm hD).1 (sums hm hD).2
    (individual y _ (fun _ _ le => ordered ht hs anti step pr hD b le))
  refine ⟨N,a,hn,g,fun k S c hS => ?_⟩
  rw [← (energy hy S c).tsum_eq]
  exact test k S c (fun j hj => hS j hj)

#print axioms single
#print axioms individual
#print axioms bounded
#print axioms width_iff
end
end Sampling.Fixed
