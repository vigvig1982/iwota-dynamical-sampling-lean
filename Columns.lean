import Blocks

open Filter Set Topology
open scoped InnerProductSpace lp
open Sampling.Scales Sampling.Blocks
namespace Sampling.Columns
noncomputable section

variable {I H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def mass (S : Finset ℕ) (c : ℕ → ℂ) := ∑ j ∈ S, ‖c j‖^2
def mix (y : ℕ → Y) (S : Finset ℕ) (c : ℕ → ℂ) := ∑ j ∈ S, c j • y j

theorem mass_nn (S : Finset ℕ) (c : ℕ → ℂ) : 0 ≤ mass S c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def Matches (e : ℕ → H) (v : I → H) (y : ℕ → ℓ²(I,ℂ)) : Prop :=
  ∀ j t, y j t = ⟪v t,e j⟫_ℂ

theorem energy {e : ℕ → H} {v : I → H} {y : ℕ → ℓ²(I,ℂ)}
    (hy : Matches e v y) (S : Finset ℕ) (c : ℕ → ℂ) :
    HasSum (fun t => ‖⟪v t,mix e S c⟫_ℂ‖^2) (‖mix y S c‖^2) := by
  have eq (t : I) : mix y S c t = ⟪v t,mix e S c⟫_ℂ := by
    simp only [mix,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,inner_sum,inner_smul_right,hy _ _]
  have hs := lp.hasSum_norm (by norm_num) (mix y S c)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, eq] using hs

theorem build (e : ℕ → H) (v : I → H)
    (h : ∀ j, Summable fun t => ‖⟪v t,e j⟫_ℂ‖^2) :
    ∃ y : ℕ → ℓ²(I,ℂ), Matches e v y := by
  have mem (j : ℕ) : Memℓp (fun t => ⟪v t,e j⟫_ℂ) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using h j
  exact ⟨fun j => ⟨_,mem j⟩,fun _ _ => rfl⟩

def Stable (y : ℕ → Y) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ S c,
    a * mass S c ≤ ‖mix y S c‖^2 ∧ ‖mix y S c‖^2 ≤ B * mass S c

theorem from_frame {e : ℕ → H} {v : I → H} (o : Orthonormal ℂ e)
    (fr : SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2)) :
    ∃ y : ℕ → ℓ²(I,ℂ), Matches e v y ∧ Stable y := by
  obtain ⟨a,B,ha,hB,h⟩ := fr
  obtain ⟨y,hy⟩ := build e v (fun j => (h (e j)).1)
  refine ⟨y,hy,a,B,ha,hB,fun S c => ?_⟩
  have b := (h (mix e S c)).2
  rw [(energy hy S c).tsum_eq,show ‖mix e S c‖^2 = mass S c from coefficient_norm e o S c] at b
  exact b

theorem to_frame [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {e : ℕ → H} {v : I → H} {y : ℕ → ℓ²(I,ℂ)} (o : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hy : Matches e v y) (st : Stable y) :
    SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) := by
  obtain ⟨a,B,ha,hB,h⟩ := st
  let C := fun i => (innerSL ℂ (v i)).restrictScalars ℝ
  apply (dense_cut_iff C _ hd).mpr
  refine ⟨a/2,B,half_pos ha,hB,?_,?_⟩
  · intro F x hx
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    have hs := energy hy c.support c
    change ∑ i ∈ F, ‖⟪v i,mix e c.support c⟫_ℂ‖^2 ≤ B*‖mix e c.support c‖^2
    rw [show ‖mix e c.support c‖^2 = mass c.support c from coefficient_norm e o _ c]
    exact (hs.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans
      (hs.tsum_eq.trans_le (h _ _).2)
  intro x hx
  by_cases hz : x = 0
  · exact ⟨∅,by simp [cut,hz]⟩
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  change mix e c.support c ≠ 0 at hz
  have lt := mul_lt_mul_of_pos_right (half_lt_self ha) (pow_pos (norm_pos_iff.mpr hz) 2)
  have b := (h c.support c).1
  rw [← show ‖mix e c.support c‖^2 = mass c.support c from coefficient_norm e o _ c] at b
  obtain ⟨F,hf⟩ := ((energy hy c.support c).eventually (lt_mem_nhds (lt.trans_le b))).exists
  exact ⟨F,hf.le⟩

/-- Applying the upper bound to one conjugated Gram row proves the
square summability used to construct the adaptive partition. -/
theorem rows {y : ℕ → Y} (st : Stable y) (i : ℕ) :
    Summable fun j => ‖⟪y i,y j⟫_ℂ‖^2 := by
  obtain ⟨a,B,_,_,h⟩ := st
  apply summable_of_sum_le (fun j => sq_nonneg _) (c:=‖y i‖^2*B)
  intro S
  let c := fun j => ⟪y j,y i⟫_ℂ
  have he : ⟪y i,mix y S c⟫_ℂ = (mass S c : ℂ) := by
    rw [mix,mass,inner_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right,show ⟪y i,y j⟫_ℂ = starRingEnd ℂ (c j) by
      exact (inner_conj_symm _ _).symm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have b := norm_inner_le_norm (𝕜:=ℂ) (y i) (mix y S c)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nn S c)] at b
  have p := pow_le_pow_left₀ (mass_nn S c) b 2
  rw [mul_pow] at p
  have q := p.trans (mul_le_mul_of_nonneg_left (h S c).2 (sq_nonneg _))
  rw [← mul_assoc,sq (mass S c)] at q
  have eq : (∑ j ∈ S, ‖⟪y i,y j⟫_ℂ‖^2) = mass S c := by
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => t^2) (norm_inner_symm (𝕜:=ℂ) _ _)
  rw [eq]
  rcases (mass_nn S c).eq_or_lt with h0|hp
  · rw [← h0]; positivity
  exact le_of_mul_le_mul_right q hp

#print axioms mass_nn
#print axioms energy
#print axioms build
#print axioms from_frame
#print axioms to_frame
#print axioms rows
end
end Sampling.Columns
