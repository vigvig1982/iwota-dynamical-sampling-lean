import Progress
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Section 6.6. Work with arbitrary finite row sets. The measurement
matrix contains the conjugate-transposed rows of the paper. -/
open Matrix
open scoped ComplexConjugate
namespace Sampling.LiftedData
noncomputable section
variable {N I J : Type*} [Fintype N]

def lift {K : Type*} (v : K → ℂ) := vecMulVec v (star v)
def read (A : Matrix I N ℂ) (X : Matrix N N ℂ) (i : I) := (A * X * Aᴴ) i i
def values (A : Matrix I N ℂ) (x : N → ℂ) (i : I) : ℝ := ‖(A *ᵥ x) i‖^2

theorem push (P : Matrix J N ℂ) (x y : N → ℂ) :
    P * (lift x - lift y) * Pᴴ = lift (P *ᵥ x) - lift (P *ᵥ y) := by
  simp only [lift,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,vecMulVec_mul,
    vecMul_conjTranspose,star_star]
#print axioms push

theorem measure (M : Matrix I N ℂ) (x y : N → ℂ) (i : I) :
    read M (lift x-lift y) i = ↑(values M x i - values M y i) := by
  rw [read,push]
  change (M *ᵥ x) i * conj ((M *ᵥ x) i) - (M *ᵥ y) i * conj ((M *ᵥ y) i) = _
  rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    Complex.ofReal_sub]
  rfl
#print axioms measure

theorem criterion (M : Matrix I N ℂ) (P : Matrix J N ℂ) :
    (∀ x y, values M x = values M y →
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j, (P *ᵥ y) j = z*(P *ᵥ x) j) ↔
    (∀ x y, read M (lift x-lift y) = 0 → P * (lift x-lift y) * Pᴴ = 0) := by
  have a (x y) : read M (lift x-lift y) = 0 ↔ values M x = values M y := by
    simp only [funext_iff,measure,Pi.zero_apply,Complex.ofReal_eq_zero,sub_eq_zero]
  have b (x y) : P * (lift x-lift y) * Pᴴ = 0 ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j, (P *ᵥ y) j = z*(P *ᵥ x) j := by
    rw [push,sub_eq_zero,← complex_phase_lift,Matrix.ext_iff]
    rfl
  simp only [a,b]
#print axioms criterion

def frob [Fintype J] (A : Matrix J J ℂ) := Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)

theorem stability [Fintype J] [Fintype I] (M : Matrix I N ℂ) (P : Matrix J N ℂ)
    {c : ℝ} (hc : 0 < c)
    (lower : ∀ x y, c * frob (P * (lift x-lift y) * Pᴴ) ≤ ‖read M (lift x-lift y)‖)
    (x y : N → ℂ) (data : I → ℝ) {ε : ℝ}
    (hx : ‖values M x - data‖ ≤ ε) (hy : ‖values M y - data‖ ≤ ε) :
    frob (lift (P *ᵥ x) - lift (P *ᵥ y)) ≤ 2*ε/c := by
  rw [le_div_iff₀ hc,mul_comm,← push]
  apply (lower x y).trans
  have h : ‖values M x - values M y‖ ≤ 2*ε := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (values M x) data (values M y),
      norm_sub_rev data (values M y)]
  have ep : 0 ≤ 2*ε := (norm_nonneg _).trans h
  apply (pi_norm_le_iff_of_nonneg ep).mpr
  intro i
  rw [measure,Complex.norm_real]
  exact (pi_norm_le_iff_of_nonneg ep).mp h i
#print axioms stability
end
end Sampling.LiftedData
