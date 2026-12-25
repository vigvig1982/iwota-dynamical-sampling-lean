import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Progress

open Set Filter MeasureTheory Real
open scoped FourierTransform
open scoped SchwartzMap ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace Sampling.Periodize
noncomputable section

variable {E W Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def bump (x : ℝ) := Real.smoothTransition (x+1) - Real.smoothTransition x

theorem smooth_bump : ContDiff ℝ ∞ bump :=
  ((Real.smoothTransition.contDiff (n:=⊤)).comp (contDiff_id.add contDiff_const)).sub
    (Real.smoothTransition.contDiff (n:=⊤))

theorem vanish {x : ℝ} (h : x ≤ -1 ∨ 1 ≤ x) : bump x = 0 := by
  unfold bump
  rcases h with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),sub_self]
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1),
    smoothTransition.one_of_one_le h,sub_self]

theorem partition {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : bump x + bump (x-1) = 1 := by
  unfold bump
  rw [sub_add_cancel, smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ x+1),
    smoothTransition.zero_of_nonpos (by linarith [h.2] : x-1 ≤ 0)]
  ring

omit [CompleteSpace E] in
theorem sampled (g : 𝓢(ℝ,E)) : Summable fun n : ℤ => ‖𝓕 g (n:ℝ)‖ := by
  exact
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 g).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite).norm_left


omit [CompleteSpace E] in
theorem modulated (g : 𝓢(ℝ,E)) (a : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (↑(-2 * π * s * a) * Complex.I) • g s) := by
  apply g.integrable.norm.mono'
  · exact (Continuous.aestronglyMeasurable (by
      apply Continuous.smul _ g.continuous
      fun_prop))
  exact Eventually.of_forall fun s => by simp [norm_smul,Complex.norm_exp]

theorem coefficient (g : 𝓢(ℝ,E)) (L : E →L[ℂ] ℂ) (a : ℝ) :
    𝓕 (fun x : ℝ => L (g x)) a = L (𝓕 g a) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul,← L.integral_comp_comm (modulated g a)]
  simp only [map_smul]

theorem scalar (g : 𝓢(ℝ,E)) (hc : HasCompactSupport (g : ℝ → E)) (L : E →L[ℂ] ℂ)
    (a : ℝ) : (∑' n : ℤ, L (g (a+n))) =
      ∑' n : ℤ, L (𝓕 g (n:ℝ)) * fourier n (a : UnitAddCircle) := by
  have hs : HasCompactSupport (fun x => L (g x)) :=
    hc.comp_left (g:=L) (map_zero _)
  have cd : ContDiff ℝ ∞ (fun x => L (g x)) :=
    (L.restrictScalars ℝ).contDiff.comp (g.smooth ⊤)
  let f := hs.toSchwartzMap cd
  have eq (x : ℝ) : 𝓕 f x = L (𝓕 g x) := coefficient g L x
  have e := f.tsum_eq_tsum_fourier a
  simp_rw [eq] at e
  exact e

#print axioms smooth_bump
#print axioms vanish
#print axioms partition
#print axioms sampled
#print axioms modulated
#print axioms coefficient
#print axioms scalar
end
end Sampling.Periodize
