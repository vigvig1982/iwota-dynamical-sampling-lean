import Progress
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Sampling.Rod
noncomputable section

def read (a b t : ℝ) := a*Real.exp (-t) - b*Real.exp (-9*t)

theorem determinant {s t : ℝ} (h : s < t) :
    0 < Real.exp (-9*s)*Real.exp (-t) - Real.exp (-s)*Real.exp (-9*t) := by
  rw [← Real.exp_add,← Real.exp_add,sub_pos,Real.exp_lt_exp]
  linarith

theorem recover {s t a b u v : ℝ} (h : s < t)
    (r : read a b s = read u v s) (q : read a b t = read u v t) :
    a = u ∧ b = v := by
  unfold read at r q
  have nz := (determinant h).ne'
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (Real.exp (-9*s)*Real.exp (-t) -
      Real.exp (-s)*Real.exp (-9*t)) * (a-u) = 0 from ?_)).resolve_left nz
    linear_combination Real.exp (-9*s) * q - Real.exp (-9*t) * r
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (Real.exp (-9*s)*Real.exp (-t) -
    Real.exp (-s)*Real.exp (-9*t)) * (b-v) = 0 from ?_)).resolve_left nz
  linear_combination Real.exp (-s) * q - Real.exp (-t) * r

theorem midpoint (a b c t : ℝ) :
    a*Real.exp (-t)*Real.sin (Real.pi/2) +
    b*Real.exp (-9*t)*Real.sin (3*(Real.pi/2)) +
    c*Real.exp (-4*t)*Real.sin (2*(Real.pi/2)) = read a b t := by
  rw [show 3*(Real.pi/2) = Real.pi/2+Real.pi by ring,
    show 2*(Real.pi/2) = Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two,Real.sin_pi]
  unfold read
  ring

#print axioms determinant
#print axioms recover
#print axioms midpoint
end
end Sampling.Rod


namespace Sampling.Grid
noncomputable section

def factor (t : ℝ) := 1 - Complex.exp ((t:ℂ) * (2*(Real.pi:ℂ)*Complex.I))
def output (r t : ℝ) := factor t * factor (t/r)

theorem zeros (t : ℝ) : factor t = 0 ↔ ∃ n : ℤ, t = n := by
  unfold factor
  rw [sub_eq_zero,eq_comm,Complex.exp_eq_one_iff]
  have nz : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp only [mul_left_inj' nz,← Complex.ofReal_intCast,Complex.ofReal_inj]

theorem axes (r : ℝ) (hr : Irrational r) (n : ℕ) :
    output r n = 0 ∧ output r (n*r) = 0 := by
  have e := (zeros n).mpr ⟨n,by simp⟩
  simp [output,e,mul_div_cancel_right₀ _ hr.ne_zero]

theorem interior (r : ℝ) (hr : Irrational r) {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    output r (j+k*r) ≠ 0 := by
  apply mul_ne_zero
  · intro e
    obtain ⟨n,hn⟩ := (zeros _).mp e
    exact ((hr.natCast_mul hk.ne').natCast_add j).ne_int n hn
  intro e
  obtain ⟨n,hn⟩ := (zeros _).mp e
  rw [add_div,mul_div_cancel_right₀ _ hr.ne_zero] at hn
  exact ((hr.natCast_div hj.ne').add_natCast k).ne_int n hn

theorem visible (j k : ℕ) :
    output (Real.sqrt 2) (j+k*Real.sqrt 2) = 0 ↔ j = 0 ∨ k = 0 := by
  constructor
  · intro h
    by_contra! n
    exact interior _ irrational_sqrt_two (Nat.pos_of_ne_zero n.1) (Nat.pos_of_ne_zero n.2) h
  rintro (rfl|rfl)
  · simpa using (axes _ irrational_sqrt_two k).2
  simpa using (axes _ irrational_sqrt_two j).1

#print axioms zeros
#print axioms axes
#print axioms interior
#print axioms visible
end
end Sampling.Grid

