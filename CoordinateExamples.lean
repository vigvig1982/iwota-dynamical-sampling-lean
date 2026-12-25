import Progress

/-! Exact two-dimensional systems for Remark 4.2 and Examples 4.4 and 7.3. -/
open Set
namespace Sampling.Coordinates
noncomputable section

abbrev Pair := ℂ × ℂ
def left (x : Pair) : Pair := (0,x.1)
def right (x : Pair) : Pair := (x.2,0)
def drive (u : ℂ) : Pair := (u,0)

/-- Stationary two-cycle. The resolvent image of the input line
at frequency −1 is exactly the line through (−1,1). -/
theorem fourier :
    (∀ x : Pair, left (left x + drive 1) + drive 1 = (1,1)) ∧
    (∀ x : Pair, (∃ u : ℂ, (-1:ℂ) • x - left x = drive u) ↔
      ∃ c : ℂ, x = (-c,c)) ∧
    (¬ ∃ c : ℂ, ((1,1) : Pair) = (-c,c)) ∧
    (2:ℂ)⁻¹ • (((1,1) : Pair) - (1,1)) = (0,0) ∧
    (2:ℂ)⁻¹ • (((1,1) : Pair) + (1,1)) = (1,1) := by
  refine ⟨by intro x; simp [left,drive],?_,?_,by simp [Prod.ext_iff],by norm_num [Prod.ext_iff]⟩
  · rintro ⟨a,b⟩
    simp only [left,drive,Prod.mk.injEq,Prod.smul_mk,Prod.mk_sub_mk,smul_eq_mul]
    constructor
    · rintro ⟨u,_,h⟩
      exact ⟨b,by linear_combination -h,rfl⟩
    · rintro ⟨c,rfl,rfl⟩
      exact ⟨b,by ring,by ring⟩
  · rintro ⟨c,h⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    rw [← hb] at ha
    norm_num at ha
#print axioms fourier

/-- Solve the full resolvent equation, including the output gain
for arbitrary scalar inputs on the unit circle. -/
theorem transient (z : ℂ) (hz : ‖z‖ = 1) :
    (∀ x, right (right x) = 0) ∧
    (∀ (u : ℂ) (x : Pair), z • x - right x = drive u ↔ x = (u/z,0)) ∧
    (∀ u : ℂ, ‖u/z‖ = ‖u‖) ∧
    ¬ ∃ R : (ℕ → ℝ) → ℝ, ∀ (x : ℕ → ℝ × ℝ) (w : ℕ → ℝ),
      (∀ n, x (n+1) = ((x n).2 + w n, 0)) →
      (∀ n, 0 < n → w n = 0) → R (fun n => (x n).1) = w 0 := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  refine ⟨fun _ => rfl,?_,fun u => by rw [norm_div,hz,div_one], transient_ambiguity⟩
  rintro u ⟨a,b⟩
  simp only [right,drive,Prod.smul_mk,Prod.mk_sub_mk,Prod.mk.injEq,smul_eq_mul,sub_zero,
    mul_eq_zero,hn,false_or]
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨(eq_div_iff hn).mpr (by rw [mul_comm,← e,sub_zero]),rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp [mul_div_cancel₀ _ hn]
#print axioms transient

def T (t : ℝ) (x : Pair) : Pair := (x.1,Real.exp t * x.2)
def swap (x : Pair) : Pair := (x.2,x.1)
def U (t : ℝ) (x : Pair) := swap (T t (swap x))
def sensor (x : Pair) := x.1+x.2

theorem interchange :
    (∀ s t x, T (s+t) x = T s (T t x) ∧ U (s+t) x = U s (U t x)) ∧
    (∀ x : Pair, ∃ a b : ℂ, x = a • T 0 (1,1) + b • T 1 (1,1)) ∧
    (∀ x y, (∀ t : ℝ, 0 ≤ t → sensor (T t x) = sensor (T t y)) → x = y) ∧
    (∀ t, sensor (T t (1,1)) = sensor (U t (1,1))) ∧ T 1 ≠ U 1 := by
  have nz : (Real.exp 1 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).ne')
  refine ⟨?_,?_,?_,by intro t; simp [T,U,swap,sensor,add_comm],?_⟩
  · intros
    simp [T,U,swap,Real.exp_add,mul_assoc]
  · rintro ⟨x,y⟩
    let b := (y-x) / ((Real.exp 1 : ℂ)-1)
    refine ⟨x-b,b,?_⟩
    have e : b*((Real.exp 1 : ℂ)-1) = y-x := div_mul_cancel₀ _ nz
    simp [T,Prod.ext_iff,-Complex.ofReal_exp]
    linear_combination -e
  · rintro ⟨x,y⟩ ⟨z,w⟩ h
    have h₀ := h 0 le_rfl
    have h₁ := h 1 zero_le_one
    simp [sensor,T,-Complex.ofReal_exp] at h₀ h₁
    have eq : y = w := sub_eq_zero.mp ((mul_eq_zero.mp (show
        ((Real.exp 1 : ℂ)-1)*(y-w) = 0 by linear_combination h₁ - h₀)).resolve_left nz)
    exact Prod.ext (by change x=z; linear_combination h₀ - eq) eq
  · intro h
    apply nz
    simpa [T,U,swap,sub_eq_zero] using congrArg Prod.snd (congrFun h (1,1))
#print axioms interchange
end
end Sampling.Coordinates
