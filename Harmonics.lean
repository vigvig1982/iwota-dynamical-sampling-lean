import Progress
import Mathlib.Analysis.Fourier.ZMod

open Filter Topology ZMod
open scoped InnerProductSpace
namespace Sampling.Harmonics
noncomputable section

variable {N : ℕ} [NeZero N] {X W Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem unit (k : ZMod N) : ‖stdAddChar k‖ = 1 := (toCircle k).norm_coe

theorem conjugate (k : ZMod N) : starRingEnd ℂ (stdAddChar (-k)) = stdAddChar k := by
  have h : stdAddChar (-k) * stdAddChar k = 1 := by
    rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp ((unit (-k)).trans_ne one_ne_zero))
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,h]
  norm_num

/-- Vector-valued Parseval for the unnormalized cyclic transform. -/
theorem parseval (x : ZMod N → W) :
    ∑ k, ‖dft x k‖^2 = (N:ℝ)*∑ j, ‖x j‖^2 := by
  have h (j : ZMod N) :
      ∑ k, stdAddChar (j*k) • dft x k = (N:ℂ) • x j := by
    have e := congrFun (dft_dft x) (-j)
    rw [dft_apply] at e
    simpa only [mul_neg,neg_neg,mul_comm j] using e
  have eq (k : ZMod N) :
      ((‖dft x k‖^2 : ℝ):ℂ) = ∑ j, ⟪x j,stdAddChar (j*k) • dft x k⟫_ℂ := by
    have en := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (dft x k)
    rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at en
    rw [← en]
    conv => lhs; lhs; rw [dft_apply]
    simp only [sum_inner,inner_smul_left,conjugate,inner_smul_right]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [eq]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← inner_sum,h,inner_smul_right,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]

omit [CompleteSpace X] in
theorem shift (x : ZMod N → X) (k : ZMod N) :
    dft (fun j => x (j+1)) k = stdAddChar k • dft x k := by
  rw [dft_apply,dft_apply,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
  simp only [Equiv.coe_addRight,smul_smul,← AddChar.map_add_eq_mul]
  rw [show k + -((j+1)*k) = -(j*k) by ring]

omit [CompleteSpace X] in
theorem apply_dft {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (C : X →L[ℂ] V) (x : ZMod N → X) (k : ZMod N) :
    dft (fun j => C (x j)) k = C (dft x k) := by
  simp only [dft_apply,map_sum,map_smul]

def transfer (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y) (k : ZMod N) :=
  C.comp ((resolvent A (stdAddChar k)).comp B)

omit [CompleteSpace X] in
theorem resolvable (A : X →L[ℂ] X) (ha : spectralRadius ℂ A < 1) (k : ZMod N) :
    stdAddChar k ∈ resolventSet ℂ A := by
  have e : ‖stdAddChar k‖₊ = 1 := by ext; exact unit k
  apply spectrum.mem_resolventSet_of_spectralRadius_lt
  rwa [e,ENNReal.coe_one]

omit [CompleteSpace X] in
theorem solved (A : X →L[ℂ] X) (ha : spectralRadius ℂ A < 1) (k : ZMod N) (x b : X) :
    stdAddChar k • x = A x + b ↔ x = resolvent A (stdAddChar k) b := by
  let T := algebraMap ℂ (X →L[ℂ] X) (stdAddChar k) - A
  have hu : IsUnit T := resolvable A ha k
  have eq : T x = stdAddChar k • x - A x := rfl
  rw [add_comm,← sub_eq_iff_eq_add,← eq]
  have inv : (resolvent A (stdAddChar k)) * T = 1 := by
    rw [spectrum.resolvent_eq (resolvable A ha k)]
    exact hu.unit.inv_val
  have rev : T * (resolvent A (stdAddChar k)) = 1 := by
    rw [spectrum.resolvent_eq (resolvable A ha k)]
    exact hu.unit.val_inv
  constructor
  · intro e
    rw [← e,← ContinuousLinearMap.mul_apply,inv,ContinuousLinearMap.one_apply]
  intro e
  rw [e,← ContinuousLinearMap.mul_apply,rev,ContinuousLinearMap.one_apply]

omit [CompleteSpace X] in
theorem multiplier (A : X →L[ℂ] X) (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) (x : ZMod N → X) (w : ZMod N → W)
    (step : ∀ j, x (j+1) = A (x j) + B (w j)) (k : ZMod N) :
    dft (fun j => C (x j)) k = transfer A B C k (dft w k) := by
  have e : (fun j => x (j+1)) = (fun j => A (x j)) + (fun j => B (w j)) := funext step
  have h := shift x k
  rw [e,map_add,Pi.add_apply,apply_dft,apply_dft] at h
  rw [apply_dft,(solved A ha k _ _).mp h.symm]
  rfl

#print axioms unit
#print axioms conjugate
#print axioms parseval
#print axioms shift
#print axioms apply_dft
#print axioms resolvable
#print axioms solved
#print axioms multiplier
end
end Sampling.Harmonics
