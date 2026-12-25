import Columns

open Filter Set Topology
open scoped InnerProductSpace lp
open Sampling.Scales Sampling.Columns
namespace Sampling.Radial
noncomputable section

def envelope (m : ℕ) (D : ℝ) (d : ℕ) :=
  if d < m then D else Real.exp (1/2) * Real.sqrt ((1/2:ℝ)^((d-m)/m)) * D

theorem nonneg {D : ℝ} (hd : 0 ≤ D) (m d : ℕ) : 0 ≤ envelope m D d := by
  unfold envelope
  split <;> positivity

theorem decay {m : ℕ} (hm : 0 < m) {D : ℝ} (hd : 0 ≤ D) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ d, envelope m D (d+2*m) ≤ (Real.exp (1/2)*D)*q^d := by
  let q := (1/2:ℝ)^(((2*m:ℕ):ℝ)⁻¹)
  have qpos : 0 < q := by unfold q; positivity
  have qe : q^(2*m) = 1/2 :=
    Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 1/2) (by omega)
  have qlt : q < 1 := by
    by_contra! h
    have := one_le_pow₀ h (n:=2*m)
    linarith
  refine ⟨q,qpos,qlt,fun d => ?_⟩
  rw [envelope,if_neg (by omega : ¬ d+2*m < m)]
  let k := ((d+2*m)-m)/m
  have ne : d ≤ m*k := by
    have h : ((d+2*m)-m) % m + m*k = (d+2*m)-m := Nat.mod_add_div _ _
    have hl := Nat.mod_lt ((d+2*m)-m) hm
    omega
  have s : Real.sqrt ((1/2:ℝ)^k) ≤ q^d := by
    rw [Real.sqrt_le_left (by positivity),← qe,← pow_mul,← pow_mul]
    apply pow_le_pow_of_le_one qpos.le qlt.le
    rw [mul_assoc,mul_comm d]
    omega
  rw [mul_right_comm (Real.exp _) D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (Real.exp_pos _).le) hd

theorem sums {m : ℕ} (hm : 0 < m) {D : ℝ} (hd : 0 ≤ D) :
    Summable (envelope m D) ∧ Summable (fun d : ℕ => (d:ℝ)*envelope m D d) := by
  obtain ⟨q,p,l,h⟩ := decay hm hd
  let C := Real.exp (1/2)*D
  have s := summable_geometric_of_lt_one p.le l
  have t := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos p])).summable
  constructor
  · apply (summable_nat_add_iff (2*m)).mp
    exact (s.mul_left C).of_nonneg_of_le (fun _ => nonneg hd _ _) h
  apply (summable_nat_add_iff (2*m)).mp
  apply ((t.add (s.mul_left ((2*m:ℕ):ℝ))).mul_left C).of_nonneg_of_le
  · exact fun _ => mul_nonneg (Nat.cast_nonneg _) (nonneg hd _ _)
  intro d
  apply (mul_le_mul_of_nonneg_left (h d) (Nat.cast_nonneg (d+2*m) : (0:ℝ) ≤ _)).trans_eq
  rw [Nat.cast_add]
  unfold C
  ring

theorem ratios (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (anti : Antitone s)
    {m : ℕ} (step : ∀ i, 2*s (i+m) ≤ s i) (i j : ℕ) (le : i ≤ j) :
    s j / s i ≤ (1/2:ℝ)^((j-i)/m) := by
  have iter (k : ℕ) : s (i+k*m) ≤ (1/2:ℝ)^k * s i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,pow_succ]
      linarith [step (i+k*m)]
  rw [div_le_iff₀ (hs i)]
  exact (anti (show i+(j-i)/m*m ≤ j by have := Nat.div_mul_le_self (j-i) m; omega)).trans
    (iter _)

variable {I : Type*}

def pattern (t : I → ℝ) (s : ℕ → ℝ) (y : ℕ → ℓ²(I,ℂ)) : Prop :=
  ∀ i z, ‖y i z‖ = Real.sqrt (s i) * Real.exp (-(s i)*t z)

theorem diag {t : I → ℝ} {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) {y : ℕ → ℓ²(I,ℂ)}
    (p : pattern t s y) (i : ℕ) : HasSum (fun z => s i * Real.exp (-2*s i*t z)) (‖y i‖^2) := by
  have eq (z : I) : ‖y i z‖^2 = s i * Real.exp (-2*s i*t z) := by
    rw [p i z,mul_pow,Real.sq_sqrt (hs i).le,pow_two,← Real.exp_add]
    ring_nf
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, eq] using lp.hasSum_norm (by norm_num) (y i)

theorem ordered {t : I → ℝ} (ht : ∀ z, 0 ≤ t z) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (anti : Antitone s) {m : ℕ} (step : ∀ i, 2*s (i+m) ≤ s i)
    {y : ℕ → ℓ²(I,ℂ)} (p : pattern t s y) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, ‖y i‖^2 ≤ D) {i j : ℕ} (le : i ≤ j) :
    ‖⟪y i,y j⟫_ℂ‖ ≤ envelope m D (offset i j) := by
  rw [offset,show i-j = 0 by omega,add_zero,envelope]
  split
  · apply (norm_inner_le_norm _ _).trans
    apply le_of_sq_le_sq _ hd
    rw [mul_pow,sq D]
    exact mul_le_mul (h i) (h j) (sq_nonneg _) hd
  rename_i H
  have ij : i+m ≤ j := by omega
  have d (k : ℕ) (S : Finset I) : ∑ z ∈ S, s k*Real.exp (-2*s k*t z) ≤ D := by
    have u := diag hs p k
    exact (u.summable.sum_le_tsum S (fun _ _ => mul_nonneg (hs k).le (Real.exp_pos _).le)).trans
      (u.tsum_eq.trans_le (h k))
  apply le_of_tendsto (lp.hasSum_inner (𝕜:=ℂ) (y i) (y j)).norm
  filter_upwards with S
  apply (norm_sum_le _ _).trans
  have eq (z : I) : ‖⟪y i z,y j z⟫_ℂ‖ =
      Real.sqrt (s i * s j)*Real.exp (-(s i+s j)*t z) := by
    rw [RCLike.inner_apply,norm_mul,RCLike.norm_conj,p i z,p j z,Real.sqrt_mul (hs i).le,
      show -(s i+s j)*t z = -(s i)*t z + -(s j)*t z by ring,Real.exp_add]
    ring
  simp_rw [eq]
  apply (Modes.gram_decay S t (fun z _ => ht z) (hs (i+m)) (step i) (hs j) (d i S) (d (i+m) S)).trans
  rw [show j-i-m = j-(i+m) by omega]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (ratios s hs anti step (i+m) j ij)) (Real.exp_pos _).le) hd

#print axioms nonneg
#print axioms decay
#print axioms sums
#print axioms ratios
#print axioms diag
#print axioms ordered
end
end Sampling.Radial
