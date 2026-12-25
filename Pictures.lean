import Figures
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
open Set
namespace Sampling.Pictures
noncomputable section

/-- The midpoint trace with equal unit amplitudes has a unique peak. -/
theorem peak (x : ℝ) (hx : x ≠ Real.log 9 / 8) :
    Rod.read 1 1 x < Rod.read 1 1 (Real.log 9 / 8) := by
  let u := Real.log 9 / 8
  have hd (t : ℝ) : deriv (Rod.read 1 1) t =
      Real.exp (-9*t) * (9 - Real.exp (8*t)) := by
    have d := ((hasDerivAt_id' t).neg.exp).sub (((hasDerivAt_id' t).const_mul (-9)).exp)
    have eq : Rod.read 1 1 = fun t => Real.exp (-t) - Real.exp (-9*t) := by
      funext t; simp [Rod.read]
    rw [eq]
    refine d.deriv.trans ?_
    simp only [Pi.neg_apply]
    rw [mul_sub,← Real.exp_add,show -9*t+8*t = -t by ring]
    ring
  have ct : Continuous (Rod.read 1 1) := by unfold Rod.read; fun_prop
  rcases lt_or_gt_of_ne hx with a|a
  · have h : StrictMonoOn (Rod.read 1 1) (Iic u) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic u) ct.continuousOn
      rw [interior_Iic]
      intro t ht
      rw [hd]
      apply mul_pos (Real.exp_pos _)
      change t < Real.log 9/8 at ht
      exact sub_pos.mpr ((Real.exp_lt_exp.mpr (show 8*t < Real.log 9 by linarith)).trans_eq
        (Real.exp_log (by norm_num)))
    exact h a.le (show u ≤ u from le_rfl) a
  · have h : StrictAntiOn (Rod.read 1 1) (Ici u) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici u) ct.continuousOn
      rw [interior_Ici]
      intro t ht
      rw [hd]
      apply mul_neg_of_pos_of_neg (Real.exp_pos _)
      change Real.log 9/8 < t at ht
      exact sub_neg.mpr ((Real.exp_log (by norm_num : (0:ℝ)<9)).symm.trans_lt
        (Real.exp_lt_exp.mpr (by linarith)))
    exact h (show u ≤ u from le_rfl) a.le a
#print axioms peak

def wave (x : ℝ) := Complex.exp ((x:ℂ) * (2*(Real.pi:ℂ)*Complex.I))

theorem periodic (x : ℝ) (k : ℤ) : wave (x + k) = wave x := by
  simp only [wave,Complex.ofReal_add,Complex.ofReal_intCast,add_mul,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]
#print axioms periodic

theorem magnitude (x : ℝ) : ‖Grid.factor x‖ = 2*|Real.sin (Real.pi*x)| := by
  unfold Grid.factor
  rw [norm_sub_rev,show (x:ℂ)*(2*(Real.pi:ℂ)*Complex.I) =
      Complex.I * ((2*(Real.pi*x) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel_left₀ _ (two_ne_zero)]
#print axioms magnitude

theorem mixed {r : ℝ} (hr : r ≠ 0) (j k : ℤ) :
    ‖Grid.output r (j+k*r)‖ = 4*|Real.sin (Real.pi*(k*r))*Real.sin (Real.pi*(j/r))| := by
  have first : Grid.factor (j+k*r) = Grid.factor (k*r) := by
    change 1 - wave _ = 1 - wave _
    rw [add_comm,periodic]
  have second : Grid.factor ((j+k*r)/r) = Grid.factor (j/r) := by
    change 1 - wave _ = 1 - wave _
    rw [add_div,mul_div_cancel_right₀ _ hr,periodic]
  rw [Grid.output,first,second,norm_mul,magnitude,magnitude,abs_mul]
  ring
#print axioms mixed

/-- The four frequencies occur with nonzero coefficients, in strictly
increasing order. This is a diagonal four-mode realization. -/
theorem simple_modes {r : ℝ} (h : 1 < r) :
    (0:ℝ) < 1/r ∧ 1/r < 1 ∧ 1 < 1+1/r ∧
      ∀ t, Grid.output r t = wave (0*t) - wave ((1/r)*t) - wave (1*t) + wave ((1+1/r)*t) := by
  have pos : 0 < 1/r := by positivity
  refine ⟨pos,(div_lt_iff₀ (by linarith : 0<r)).mpr (by linarith),by linarith,?_⟩
  intro t
  have eq : wave ((1+1/r)*t) = wave t * wave (t/r) := by
    rw [show (1+1/r)*t = t+t/r by ring]
    simp [wave,add_mul,Complex.exp_add]
  rw [eq,one_mul,zero_mul,show (1/r)*t = t/r by ring,show wave 0 = 1 by simp [wave]]
  change (1 - wave t)*(1-wave (t/r)) = _
  ring
#print axioms simple_modes
end
end Sampling.Pictures
