import Dense
import Convolver
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
open Filter Set MeasureTheory Topology FourierTransform
open Sampling.ProfileFigure
namespace Sampling.High
noncomputable section

def phase (w t : ℝ) := Complex.exp ((w*t : ℝ) * Complex.I)

theorem unit (w t) : ‖phase w t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem decay {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (F : ℝ → Y) :
    Tendsto (fun w : ℝ => ∫ t : ℝ, phase (-w) t • F t) (cocompact ℝ) (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact F).comp
    (tendsto_cocompact_mul_right₀ (a := (2 * Real.pi)⁻¹) (by positivity))
  refine h.congr fun w => ?_
  apply integral_congr_ae
  filter_upwards with t
  change (↑(Real.fourierChar (-(t*(w*(2*Real.pi)⁻¹)))) : ℂ) • F t = _
  rw [Real.fourierChar_apply,phase,show 2*Real.pi * -(t*(w*(2*Real.pi)⁻¹)) = -w*t by
    have hn := Real.pi_ne_zero
    field_simp]

theorem no_uniform_gain (K : Set ℝ) (h : ∀ R : ℝ, ∃ w ∈ K, R < |w|) (c : ℝ) (hc : 0 < c) :
    ∃ w ∈ K, ‖response w‖ < c := by
  obtain ⟨w,hw,large⟩ := h c⁻¹
  refine ⟨w,hw,?_⟩
  rw [magnitude]
  have l : c⁻¹ < Real.sqrt (1+w^2) := large.trans_le
    ((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith))
  simpa using one_div_lt_one_div_of_lt (inv_pos.mpr hc) l

theorem aliasing (w : ℝ) {h : ℝ} (hh : 0 < h) :
    let v := w + 2*Real.pi/h
    v ≠ w ∧ ∃ a b : ℂ, a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ∀ n : ℤ, phase w (n*h) * (response w*a) = phase v (n*h) * (response v*b) := by
  let v := w+2*Real.pi/h
  have ne : w ≠ v := (lt_add_of_pos_right w (show 0<2*Real.pi/h by positivity)).ne
  let d (u : ℝ) := 1 + (u:ℂ)*Complex.I
  have nz (u) : d u ≠ 0 := fun e => by have := congrArg Complex.re e; simp [d] at this
  refine ⟨ne.symm,d w,d v,fun e => ne (by simpa [d] using congrArg Complex.im e),nz w,nz v,?_⟩
  intro n
  change phase w _ * ((d w)⁻¹*d w) = phase v _ * ((d v)⁻¹*d v)
  have e : v*(n*h) = w*(n*h) + n*(2*Real.pi) := by unfold v; field_simp
  rw [inv_mul_cancel₀ (nz w),inv_mul_cancel₀ (nz v),phase,phase,e,Complex.ofReal_add,add_mul,
    Complex.exp_add,show (↑((n:ℝ)*(2*Real.pi)) : ℂ)*Complex.I =
      (n:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one,mul_one]

/-- Finite sets of times include every fixed rectangle. The generator is
an integer multiple of the first clock's angular frequency. -/
theorem unstable {ι : Type*} [Fintype ι] (t : ι → ℝ) {h : ℝ} (hh : 0 < h)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, R < 2*Real.pi*n/h ∧
      (∀ j : ℕ, phase (2*Real.pi*n/h) (j*h) = 1) ∧
      ∀ i, ‖phase (2*Real.pi*n/h) (t i) - phase 0 (t i)‖ < ε := by
  let w := fun n : ℕ => 2*Real.pi*n/h
  let x := fun (n : ℕ) (i : ι) => phase (w n) (t i)
  have bounded : ∀ n, x n ∈ Metric.closedBall 0 1 := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (unit _ _).le
  obtain ⟨a,_,φ,mono,conv⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq bounded
  obtain ⟨N,tail⟩ := Metric.tendsto_atTop.mp conv (ε/2) (by positivity)
  obtain ⟨L,large⟩ := exists_nat_gt (R*h/(2*Real.pi))
  let j := N+φ N+L
  let n := φ j-φ N
  have bound : L ≤ n := by
    have lower : N + φ N + L ≤ φ j := mono.id_le j
    unfold n
    omega
  have big : R < w n := by
    unfold w
    rw [lt_div_iff₀ hh,mul_comm (2*Real.pi)]
    exact (div_lt_iff₀ (by positivity : 0<2*Real.pi)).mp
      (large.trans_le (by exact_mod_cast bound))
  refine ⟨n,big,?_,?_⟩
  · intro l
    unfold phase
    rw [show (2*Real.pi*n/h)*(l*h) = (n*l:ℕ)*(2*Real.pi) by push_cast; field_simp]
    convert Complex.exp_int_mul_two_pi_mul_I ((n*l:ℕ):ℤ) using 2
    push_cast
    ring
  intro i
  have close : ‖x (φ j) - x (φ N)‖ < ε := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ a _).trans_lt ?_
    rw [dist_comm a]
    exact (add_lt_add (tail j (by unfold j;omega)) (tail N le_rfl)).trans_eq (by ring)
  have eq : x (φ j) i = phase (w n) (t i) * x (φ N) i := by
    have wn : w (φ j) = w n + w (φ N) := by
      unfold w n
      rw [Nat.cast_sub (mono.monotone (by unfold j; omega))]
      ring
    unfold x phase
    rw [wn,add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  have part : ‖x (φ j) i - x (φ N) i‖ < ε :=
    (norm_le_pi_norm (x (φ j) - x (φ N)) i).trans_lt close
  rw [eq, ← sub_one_mul,norm_mul,show ‖x (φ N) i‖ = 1 from unit _ _,mul_one] at part
  rw [show phase 0 (t i) = 1 by simp [phase]]
  exact part

#print axioms unit
#print axioms decay
#print axioms no_uniform_gain
#print axioms aliasing
#print axioms unstable
end
end Sampling.High
