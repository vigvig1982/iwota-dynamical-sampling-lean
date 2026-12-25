import Consequences

open MeasureTheory Set
open Sampling.Bins Sampling.Mild
namespace Sampling.Quadrature
noncomputable section

/-- A right-endpoint rule. The variation function can include jump
charges at arbitrary unknown locations. Only its total enters the bound. -/
def rule (u : ℕ → ℝ) (n : ℕ) (f : ℝ → ℂ) :=
  ∑ j ∈ Finset.range n, (u (j+1)-u j) • f (u (j+1))

def control (l r : ℝ) (f : ℝ → ℂ) (V : ℝ → ℝ) : Prop :=
  MonotoneOn V (Icc l r) ∧ ∀ x y, l ≤ x → x ≤ y → y ≤ r → ‖f y-f x‖ ≤ V y - V x

theorem error {l r h : ℝ} (u : ℕ → ℝ) (n : ℕ) (first : u 0 = l) (last : u n = r)
    (inc : Monotone u) (mesh : ∀ j < n, u (j+1)-u j ≤ h)
    (f : ℝ → ℂ) (hf : IntervalIntegrable f volume l r)
    (V : ℝ → ℝ) (hv : control l r f V) :
    ‖rule u n f - ∫ x in l..r, f x‖ ≤ (V r - V l)*h := by
  have lr : l ≤ r := by rw [← first,← last]; exact inc (Nat.zero_le _)
  have left (j : ℕ) : l ≤ u j := by rw [← first]; exact inc (Nat.zero_le _)
  have right (j : ℕ) (hj : j < n) : u (j+1) ≤ r := by rw [← last]; exact inc hj
  have step (j : ℕ) : u j ≤ u (j+1) := inc (Nat.le_succ _)
  have hint (j : ℕ) (hj : j < n) : IntervalIntegrable f volume (u j) (u (j+1)) := by
    apply hf.mono_set
    rw [uIcc_of_le (step j),uIcc_of_le lr]
    exact Icc_subset_Icc (left j) (right j hj)
  have sum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [first,last] at sum
  rw [rule,← sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have eq : (∑ j ∈ Finset.range n, (V (u (j+1))-V (u j))*h) = (V r-V l)*h := by
    rw [← Finset.sum_mul,Finset.sum_range_sub (fun j => V (u j)),first,last]
  rw [← eq]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have L := left j
  have R := right j hj'
  have S := step j
  have nn : 0 ≤ V (u (j+1))-V (u j) :=
    sub_nonneg.mpr (hv.1 ⟨L,S.trans R⟩ ⟨L.trans S,R⟩ S)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mesh j hj') nn)
  rw [← intervalIntegral.integral_const,← intervalIntegral.integral_sub
    intervalIntegrable_const (hint j hj'),← abs_of_nonneg (sub_nonneg.mpr S)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le S] at hx
  exact (hv.2 x _ (L.trans hx.1.le) hx.2 R).trans
    (sub_le_sub_left (hv.1 ⟨L,S.trans R⟩ ⟨L.trans hx.1.le,hx.2.trans R⟩ hx.1.le) _)

def integrand (l r : ℝ) (k : ℕ) (Z F : ℝ → ℂ) (t : ℝ) :=
  harmonic l r k t * velocity l r k * Z t + harmonic l r k t * F t

def reading (l r : ℝ) (u : ℕ → ℝ) (n : ℕ) (Z F : ℝ → ℂ) (k : ℕ) :=
  Z r - Z l - rule u n (integrand l r k Z F)

theorem reading_bound {l r h : ℝ} (u : ℕ → ℝ) (n : ℕ) (first : u 0 = l) (last : u n = r)
    (inc : Monotone u) (mesh : ∀ j < n, u (j+1)-u j ≤ h)
    {Z F : ℝ → ℂ} (iZ : IntervalIntegrable Z volume l r) (iF : IntervalIntegrable F volume l r)
    (k : ℕ) (V : ℝ → ℝ) (hv : control l r (integrand l r k Z F) V) :
    ‖reading l r u n Z F k - sample l r k Z F‖ ≤ (V r-V l)*h := by
  have hc : Continuous (harmonic l r k) :=
    continuous_iff_continuousAt.mpr fun v => (harmonic_deriv k v).continuousAt
  have hi : IntervalIntegrable (integrand l r k Z F) volume l r :=
    (iZ.continuousOn_mul (hc.mul continuous_const).continuousOn).add
      (iF.continuousOn_mul hc.continuousOn)
  rw [reading,sample,sub_sub_sub_cancel_left,norm_sub_rev]
  exact error u n first last inc mesh _ hi V hv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r τ : ℝ} {η : ℝ → X}

/-- From finitely many values of both noisy channels to a time and
amplitude certificate, without an assumed quadrature error. -/
theorem measured (a : Sensor T g q) (x d : X) (ht : τ ∈ Ioc l r)
    (hi : IntervalIntegrable η volume l r)
    (Z F : ℝ → ℂ) (iZ : IntervalIntegrable Z volume l r) (iF : IntervalIntegrable F volume l r)
    (c : ℂ) {δ γ ρ h L σ ε : ℝ}
    (hz : ∀ v ∈ Icc l r, ‖Z v - g (path T l η x d τ v)‖ ≤ δ)
    (hf : ∀ v ∈ Ioc l r, ‖F v - q (path T l η x d τ v)‖ ≤ γ)
    (osc : ∀ v ∈ Ioc l r, ‖g (η v) - c‖ ≤ ρ)
    (u : ℕ → ℝ) (n : ℕ) (first : u 0 = l) (last : u n = r)
    (inc : Monotone u) (mesh : ∀ j < n, u (j+1)-u j ≤ h) (hn : 0 ≤ h)
    (var : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ V, control l r (integrand l r k Z F) V ∧ V r-V l ≤ L)
    (total : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → L*h + cost l r k δ γ ≤ σ)
    (budget : σ + ρ*(r-l) ≤ ε) (nz : reading l r u n Z F 1 ≠ 0) :
    let m := reading l r u n Z F
    let w := nearest (m 2 / m 1)
    let t := unroll l r w
    let D := (r-l)*ε/‖m 1‖
    ‖m 1‖ - ε ≤ ‖g d‖ ∧ t ∈ Ioc l r ∧
      ‖m 1/w - g d‖ ≤ 5*ε ∧
      ‖w - node l r τ‖ ≤ 4*ε/‖m 1‖ ∧
      (l+D < t → t+D ≤ r → |t-τ| ≤ D) := by
  refine measured_estimate a x d ht hi Z F iZ iF c hz hf osc (reading l r u n Z F)
    ?_ total budget nz
  intro k hk hk'
  obtain ⟨V,hv,le⟩ := var k hk hk'
  exact (reading_bound u n first last inc mesh iZ iF k V hv).trans
    (mul_le_mul_of_nonneg_right le hn)

#print axioms error
#print axioms reading_bound
#print axioms measured
end
end Sampling.Quadrature
