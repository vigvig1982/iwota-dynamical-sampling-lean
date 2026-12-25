import Harmonics

open Filter Topology ZMod
open Sampling.Harmonics Sampling.Filters
namespace Sampling.Cycles
noncomputable section

variable {N : ℕ} [NeZero N] {X W Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def gain (N : ℕ) [NeZero N] (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y) (K : ℝ) :=
  ∀ k : ZMod N, ∀ w : W, Real.sqrt (N:ℝ) * ‖w‖ ≤ K * ‖transfer A B C k w‖

variable (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)

/- The frequency left inverses are obtained on all of Y by orthogonal projection. -/
omit [CompleteSpace X] in
theorem inverses {K : ℝ} (hk : 0 ≤ K) (g : gain N A B C K) :
    ∃ L : ZMod N → Y →L[ℂ] W, (∀ k w, L k (transfer A B C k w) = w) ∧
      ∀ k y, Real.sqrt (N:ℝ)*‖L k y‖ ≤ K*‖y‖ := by
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have rt := Real.sqrt_pos_of_pos np
  have e (k : ZMod N) := (linear_recovery (transfer A B C k).toLinearMap
    (LinearMap.id : W →ₗ[ℂ] W) (div_nonneg hk rt.le)).mpr (by
      intro w
      change ‖w‖ ≤ K / Real.sqrt (N:ℝ) * ‖transfer A B C k w‖
      rw [div_mul_eq_mul_div,le_div_iff₀' rt]
      exact g k w)
  choose L bd ex using e
  refine ⟨L,ex,fun k y => ?_⟩
  rw [← le_div_iff₀' rt,← div_mul_eq_mul_div]
  exact ((L k).le_opNorm y).trans (mul_le_mul_of_nonneg_right (bd k) (norm_nonneg _))

def channel (L : ZMod N → Y →L[ℂ] W) : (ZMod N → Y) →ₗ[ℂ] (ZMod N → W) where
  toFun d k := L k (d k)
  map_add' x y := funext fun k => (L k).map_add (x k) (y k)
  map_smul' a x := funext fun k => (L k).map_smul a (x k)

def synthesis (L : ZMod N → Y →L[ℂ] W) : (ZMod N → Y) →ₗ[ℂ] (ZMod N → W) :=
  dft.symm.toLinearMap.comp ((channel L).comp dft.toLinearMap)

omit [CompleteSpace Y] [CompleteSpace W] in
theorem spectrum_of_synthesis (L : ZMod N → Y →L[ℂ] W) (d : ZMod N → Y) :
    dft (synthesis L d) = fun k => L k (dft d k) :=
  dft.apply_symm_apply (channel L (dft d))

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace W] in
theorem recover (ha : spectralRadius ℂ A < 1)
    (L : ZMod N → Y →L[ℂ] W) (left : ∀ k w, L k (transfer A B C k w) = w)
    (x : ZMod N → X) (w : ZMod N → W) (step : ∀ j, x (j+1) = A (x j) + B (w j)) :
    synthesis L (fun j => C (x j)) = w := by
  apply dft.injective
  rw [spectrum_of_synthesis]
  ext1 k
  rw [multiplier A ha B C x w step,left]

omit [CompleteSpace Y] [CompleteSpace W] in
theorem estimate {K : ℝ}
    (L : ZMod N → Y →L[ℂ] W) (bd : ∀ k y, Real.sqrt (N:ℝ)*‖L k y‖ ≤ K*‖y‖)
    (d : ZMod N → Y) (R : ℝ) (hd : ∀ j, ‖d j‖ ≤ R) :
    (∑ j, ‖synthesis L d j‖^2) ≤ (K*R)^2 := by
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have e (k : ZMod N) : (N:ℝ)*‖dft (synthesis L d) k‖^2 ≤ K^2*‖dft d k‖^2 := by
    rw [spectrum_of_synthesis]
    have h := pow_le_pow_left₀ (by positivity) (bd k (dft d k)) 2
    rwa [mul_pow,Real.sq_sqrt np.le,mul_pow] at h
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => e k)
  rw [← Finset.mul_sum,← Finset.mul_sum,parseval,parseval] at h
  have g : (∑ j, ‖d j‖^2) ≤ (N:ℝ)*R^2 := by
    apply le_trans (Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hd j) 2))
    simp [ZMod.card]
  apply le_of_mul_le_mul_left _ np
  apply le_of_mul_le_mul_left _ np
  exact (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g np.le)
    (sq_nonneg _))).trans_eq (by ring)

#print axioms inverses
#print axioms spectrum_of_synthesis
#print axioms recover
#print axioms estimate
end
end Sampling.Cycles
