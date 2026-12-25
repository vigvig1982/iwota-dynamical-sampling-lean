import Quadrature
import Mathlib.Topology.EMetricSpace.BoundedVariation

open MeasureTheory Set
open Sampling.Bins Sampling.Mild
namespace Sampling.Quadrature
noncomputable section

/-- The cumulative total variation produces the monotone majorant,
including for discontinuous complex integrands with jumps. -/
theorem variation_control {l r L : ℝ} (hlr : l ≤ r) (f : ℝ → ℂ)
    (hb : BoundedVariationOn f (Icc l r)) (hL : (eVariationOn f (Icc l r)).toReal ≤ L) :
    ∃ V, control l r f V ∧ V r - V l ≤ L := by
  have loc := hb.locallyBoundedVariationOn
  have start : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  refine ⟨variationOnFromTo f (Icc l r) l, ⟨variationOnFromTo.monotoneOn loc start, ?_⟩, ?_⟩
  · intro x y lx xy yr
    have xs : x ∈ Icc l r := ⟨lx, xy.trans yr⟩
    have ys : y ∈ Icc l r := ⟨lx.trans xy, yr⟩
    rw [← variationOnFromTo.add loc start xs ys, add_sub_cancel_left,
        variationOnFromTo.eq_of_le f _ xy, ← dist_eq_norm]
    exact (loc x y xs ys).dist_le ⟨ys,xy,le_rfl⟩ ⟨xs,le_rfl,xy⟩
  · rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le f _ hlr, inter_self]
    exact hL
#print axioms variation_control

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r τ : ℝ} {η : ℝ → X}

/-- From finitely many values of both noisy channels to a time and
amplitude certificate, without an assumed quadrature error. -/
theorem finite_rule (a : Sensor T g q) (x d : X) (ht : τ ∈ Ioc l r)
    (hi : IntervalIntegrable η volume l r)
    (Z F : ℝ → ℂ) (iZ : IntervalIntegrable Z volume l r) (iF : IntervalIntegrable F volume l r)
    (c : ℂ) {δ γ ρ h L σ ε : ℝ}
    (hz : ∀ v ∈ Icc l r, ‖Z v - g (path T l η x d τ v)‖ ≤ δ)
    (hf : ∀ v ∈ Ioc l r, ‖F v - q (path T l η x d τ v)‖ ≤ γ)
    (osc : ∀ v ∈ Ioc l r, ‖g (η v) - c‖ ≤ ρ)
    (u : ℕ → ℝ) (n : ℕ) (first : u 0 = l) (last : u n = r)
    (inc : Monotone u) (mesh : ∀ j < n, u (j+1)-u j ≤ h) (hn : 0 ≤ h)
    (var : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → BoundedVariationOn (integrand l r k Z F) (Icc l r) ∧
      (eVariationOn (integrand l r k Z F) (Icc l r)).toReal ≤ L)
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
  apply measured a x d ht hi Z F iZ iF c hz hf osc u n first last inc mesh hn _ total budget nz
  intro k hk hk'
  exact variation_control (ht.1.le.trans ht.2) _ (var k hk hk').1 (var k hk hk').2
#print axioms finite_rule
end
end Sampling.Quadrature
