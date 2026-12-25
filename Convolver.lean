import Progress
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open Set Filter MeasureTheory FourierTransform
open scoped Topology BoundedContinuousFunction SchwartzMap
namespace Sampling.Convolver
noncomputable section

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

def wave (a t : ℝ) := Complex.exp (↑(2 * Real.pi * t * a) * Complex.I)

theorem norm_wave (a t : ℝ) : ‖wave a t‖ = 1 := by
  simp [wave,Complex.norm_exp]

def tone (a : ℝ) (w : W) : ℝ →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => wave a t • w)
    (by unfold wave; fun_prop) ‖w‖ (fun t => by simp [norm_smul,norm_wave])

theorem pure_norm (a : ℝ) (w : W) : ‖tone a w‖ = ‖w‖ := by
  have e (t : ℝ) : ‖tone a w t‖ = ‖w‖ := by
    change ‖wave a t • w‖ = _
    rw [norm_smul,norm_wave,one_mul]
  exact le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun t => (e t).le))
    ((e 0).symm.trans_le ((tone a w).norm_coe_le_norm 0))

variable (F : ℝ → Y →L[ℂ] W)

def convolve (y : ℝ →ᵇ Y) (t : ℝ) := ∫ s, F s (y (t-s))

theorem integrable (cf : Continuous F) (hf : Integrable F) (y : ℝ →ᵇ Y) (t : ℝ) :
    Integrable (fun s => F s (y (t-s))) := by
  apply (hf.norm.mul_const ‖y‖).mono'
  · exact (cf.clm_apply (y.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  exact Eventually.of_forall fun s => ((F s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (norm_nonneg _))

theorem norm_bound (hf : Integrable F) (y : ℝ →ᵇ Y) (t : ℝ) :
    ‖convolve F y t‖ ≤ (∫ s, ‖F s‖)*‖y‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const ‖y‖)
    (Eventually.of_forall fun s => ((F s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (norm_nonneg _)))

theorem operator (cf : Continuous F) (hf : Integrable F) :
    ∃ D : (ℝ →ᵇ Y) →L[ℂ] (ℝ →ᵇ W), ‖D‖ ≤ (∫ s, ‖F s‖) ∧ ∀ y t, D y t = convolve F y t := by
  have c (y : ℝ →ᵇ Y) : Continuous (convolve F y) := by
    apply continuous_of_dominated (fun t => (integrable F cf hf y t).aestronglyMeasurable)
      _ (hf.norm.mul_const ‖y‖)
    · exact Eventually.of_forall fun s =>
        (F s).continuous.comp (y.continuous.comp (continuous_id.sub continuous_const))
    exact fun t => Eventually.of_forall fun s => ((F s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (norm_nonneg _))
  let R := fun y => BoundedContinuousFunction.ofNormedAddCommGroup
    (convolve F y) (c y) _ (norm_bound F hf y)
  let T : (ℝ →ᵇ Y) →ₗ[ℂ] (ℝ →ᵇ W) := {
    toFun := R
    map_add' := by
      intro y z
      ext1 t
      change convolve F (y+z) t = convolve F y t + convolve F z t
      simp only [convolve,BoundedContinuousFunction.add_apply,map_add,
        integral_add (integrable F cf hf y t) (integrable F cf hf z t)]
    map_smul' := by
      intro a y
      ext1 t
      change convolve F (a • y) t = a • convolve F y t
      simp only [convolve,BoundedContinuousFunction.smul_apply,map_smul,integral_smul] }
  have hn : 0 ≤ ∫ s, ‖F s‖ := integral_nonneg fun _ => norm_nonneg _
  have b (y) : ‖T y‖ ≤ (∫ s, ‖F s‖)*‖y‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hn (norm_nonneg _))).mpr (norm_bound F hf y)
  exact ⟨T.mkContinuous _ b,LinearMap.mkContinuous_norm_le T hn b,fun _ _ => rfl⟩

theorem harmonic (cf : Continuous F) (hf : Integrable F) (a : ℝ) (y : Y) (t : ℝ) :
    convolve F (tone a y) t = wave a t • (𝓕 F a) y := by
  let z := fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * a) * Complex.I)
  have hi : Integrable (fun s => z s • F s) := by
    apply hf.norm.mono'
    · have hz : Continuous z := by unfold z; fun_prop
      exact (hz.smul cf).aestronglyMeasurable
    exact Eventually.of_forall fun s => by simp [norm_smul,z,Complex.norm_exp]
  rw [Real.fourier_real_eq_integral_exp_smul,ContinuousLinearMap.integral_apply hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  change F s (wave a (t-s) • y) = wave a t • (z s • F s) y
  have eq : wave a (t-s) = wave a t * z s := by
    unfold wave z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eq,map_smul,mul_smul,ContinuousLinearMap.smul_apply]

#print axioms norm_wave
#print axioms pure_norm
#print axioms integrable
#print axioms norm_bound
#print axioms operator
#print axioms harmonic
end
end Sampling.Convolver
