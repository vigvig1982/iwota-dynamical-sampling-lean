import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Observation windows, forcing and visible spectra in dynamical sampling
Lean 4 companion for the IWOTA paper.
All theorem names and assumptions are audited below and in the project index.
-/

/-! ## DynamicalSampling -/
section ProofsDynamicalSampling
/-!
# Observation windows, forcing and visible spectra in dynamical sampling

Lean companion to the IWOTA survey. See Appendix A of the article for
the mathematical interpretation and scope of the checked declarations.
Each theorem is followed in its section by an audit of its axioms.
-/

section SamplingResults

/-! Localization for the real part of a Hermitian quadratic form.
  Indices are restricted to the support of a finitely supported test vector.
  Each mask is a window, b i is squared coordinate mass, w i j is the real
  contribution including both coefficients. K bounds the lost interactions. -/
namespace Sampling
open Finset
variable {I Z : Type*} [Fintype I] [Fintype Z]

theorem block_localization
    (w K : I → I → ℝ) (b : I → ℝ) (m : Z → I → ℝ)
    (a N R : ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (overlap : ∀ i, ∑ z, m z i = N)
    (localBound : ∀ z, a * (∑ i, b i * m z i) ≤
      ∑ i, ∑ j, w i j * (m z i * m z j))
    (loss : ∀ i j, w i j * ((∑ z, m z i * m z j) - N) ≤
      (b i * K i j + b j * K i j) / 2)
    (row : ∀ i, ∑ j, K i j ≤ R) (col : ∀ j, ∑ i, K i j ≤ R) :
    (N * a - R) * (∑ i, b i) ≤ N * (∑ i, ∑ j, w i j) := by
  have hloc := sum_le_sum (s := univ) (fun z _ => localBound z)
  have hmass : ∑ z, a * (∑ i, b i * m z i) = a * ((∑ i, b i) * N) := by
    rw [← mul_sum, sum_comm]
    simp_rw [← mul_sum, overlap, ← sum_mul]
  rw [hmass] at hloc
  have hrev : ∑ z, ∑ i, ∑ j, w i j * (m z i * m z j) =
      ∑ i, ∑ j, w i j * ∑ z, m z i * m z j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [hrev] at hloc
  have hr : ∑ i, ∑ j, b i * K i j ≤ (∑ i, b i) * R := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (hb i)
  have hc : ∑ i, ∑ j, b j * K i j ≤ (∑ i, b i) * R := by
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (col j) (hb j)
  have hd := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => loss i j))
  simp_rw [mul_sub, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_add_distrib] at hd
  linarith

/-- In the peak-coordinate argument, some centre has simultaneously small
local data and a controlled weighted neighborhood. -/
theorem good_centre (b u v : I → ℝ) (C D : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hs : (∑ i, (u i + v i)) < ∑ i, b i)
    (hC : 0 < C) (hD : 0 < D) :
    ∃ i, 0 < b i ∧ C * u i < C * b i ∧ D * v i < D * b i := by
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt hs
  refine ⟨i, by linarith [hu i, hv i], ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (by linarith [hv i]) hC
  · exact mul_lt_mul_of_pos_left (by linarith [hu i]) hD

#print axioms block_localization
#print axioms good_centre
end Sampling


/-! Finite windows for analytic observations. Here X and Y can be the real
restrictions of complex Hilbert spaces. No differentiation of a series of
squares or compactness assumption on the unit sphere is required. -/
open Set Filter Topology
namespace Sampling

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Analytic continuation into a closed subspace on the positive half-line. -/
theorem analytic_mem_closed (S : Submodule ℝ E) (hc : IsClosed (S : Set E))
    (f : ℝ → E) (ha : AnalyticOnNhd ℝ f (Ioi 0))
    {h : ℝ} (hh : 0 < h) (hm : ∀ t ∈ Ioo 0 h, f t ∈ S) :
    ∀ t ∈ Ioi (0:ℝ), f t ∈ S := by
  letI : IsClosed (S : Set E) := hc
  let q : E →L[ℝ] (E ⧸ S) := S.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le S x)
  have hq (x : E) : q x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  have hqa : AnalyticOnNhd ℝ (q ∘ f) (Ioi 0) :=
    fun t ht => (q.analyticAt _).comp (ha t ht)
  have he : (q ∘ f) =ᶠ[𝓝 (h / 2)] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show h / 2 ∈ Ioo 0 h from
      ⟨by linarith, by linarith⟩)] with t ht
    exact (hq _).mpr (hm t ht)
  have heq := hqa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioi (show h / 2 ∈ Ioi 0 by exact half_pos hh) he
  exact fun t ht => (hq _).mp (heq ht)

/-- Maps controlled by the small-window observation size p. -/
def controlled (p : X → ℝ) : Submodule ℝ (X →L[ℝ] Y) where
  carrier := {B | ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ‖B x‖ ≤ K * p x}
  zero_mem' := ⟨0, le_rfl, fun x => by simp⟩
  add_mem' := by
    rintro A B ⟨a, ha, hA⟩ ⟨b, hb, hB⟩
    refine ⟨a+b, add_nonneg ha hb, fun x => ?_⟩
    rw [add_mul, ContinuousLinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hA x) (hB x))
  smul_mem' := by
    rintro c A ⟨a, ha, hA⟩
    refine ⟨‖c‖*a, mul_nonneg (norm_nonneg _) ha, fun x => ?_⟩
    rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

/-- The window propagation theorem. F(t) is the short-window analysis
operator shifted by t. A finite set of translates detects each unit vector
at level c. Early translates are already bounded by p. -/
theorem window_propagation (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (F : ℝ → X →L[ℝ] Y) (ha : AnalyticOnNhd ℝ F (Ioi 0))
    {h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    (early : ∀ t ∈ Ico 0 h, ∀ x, ‖F t x‖ ≤ p x)
    {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (cover : ∀ x : X, ‖x‖ = 1 → ∃ i, c ≤ ‖F (s i) x‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 → δ ≤ p x := by
  let D : Submodule ℝ (X →L[ℝ] Y) := controlled p
  have short (t : ℝ) (ht : t ∈ Ico 0 h) : F t ∈ D :=
    ⟨1, zero_le_one, fun x => by simpa only [one_mul] using early t ht x⟩
  have allpos := analytic_mem_closed D.topologicalClosure D.isClosed_topologicalClosure
    F ha hh (fun t ht => D.le_topologicalClosure (short t ⟨ht.1.le, ht.2⟩))
  have app (i : ι) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, ‖x‖ = 1 →
      ‖F (s i) x‖ ≤ c / 2 + K * p x := by
    have hm : F (s i) ∈ closure (D : Set (X →L[ℝ] Y)) := by
      rcases (hs i).eq_or_lt with hi | hi
      · exact subset_closure (short _ ⟨hs i, hi ▸ hh⟩)
      · exact allpos _ hi
    obtain ⟨B, hB, hdist⟩ := Metric.mem_closure_iff.mp hm (c/2) (half_pos hc)
    rw [dist_eq_norm] at hdist
    obtain ⟨K,hK,hbound⟩ := hB
    refine ⟨K,hK,fun x hx => ?_⟩
    have hd := (F (s i) - B).le_opNorm x
    rw [hx, mul_one, ContinuousLinearMap.sub_apply] at hd
    exact (norm_le_norm_sub_add (F (s i) x) (B x)).trans
      (add_le_add (hd.trans hdist.le) (hbound x))
  choose K hK hbound using app
  let M := 1 + ∑ i, K i
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
  have hM : 0 < M := by dsimp [M]; linarith
  refine ⟨c / 2 / M, div_pos (half_pos hc) hM, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := cover x hx
  have hKi : K i ≤ M := by
    have hle : K i ≤ ∑ j, K j := Finset.single_le_sum (f := K)
      (fun j _ => hK j) (Finset.mem_univ i)
    dsimp [M]
    linarith
  rw [div_le_iff₀ hM, mul_comm]
  have hmult := mul_le_mul_of_nonneg_right hKi (hp x)
  linarith [hbound i x hx]

#print axioms analytic_mem_closed
#print axioms window_propagation
end Sampling

namespace Sampling
open Set
/-- E t x is the L² norm of the observation up to t.  F b s analyzes the
interval from s to s+b.  The proof constructs a finite cover and propagates
a uniform lower bound to any prescribed positive length. -/
theorem all_lengths {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : ℝ → X → ℝ) (F : ℝ → ℝ → X →L[ℝ] Y)
    (mono : ∀ x, MonotoneOn (fun t => E t x) (Ici 0))
    (zero : ∀ x, E 0 x = 0)
    (cut : ∀ b > 0, ∀ s ≥ 0, ∀ x, ‖F b s x‖ ≤ E (s+b) x)
    (join : ∀ b > 0, ∀ s ≥ 0, ∀ x, E (s+b) x ≤ E s x + ‖F b s x‖)
    (an : ∀ b > 0, AnalyticOnNhd ℝ (F b) (Ioi 0))
    {T a : ℝ} (ht : 0 < T) (ha : 0 < a) (low : ∀ x : X, ‖x‖ = 1 → a ≤ E T x)
    (L : ℝ) (hl : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 → δ ≤ E L x := by
  let b := L/2
  have hb : 0 < b := half_pos hl
  obtain ⟨n, hn⟩ := exists_nat_gt (T/b)
  have hN : 0 < (n : ℝ) := lt_trans (div_pos ht hb) hn
  have hcov : T < (n:ℝ) * b := (div_lt_iff₀ hb).mp hn
  let c := a / (n:ℝ)
  have hc : 0 < c := div_pos ha hN
  have ep (x : X) : 0 ≤ E L x := by
    simpa only [zero] using (mono x (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
      (show L ∈ Ici 0 from hl.le) hl.le)
  have early (t : ℝ) (ht' : t ∈ Ico 0 b) (x : X) : ‖F b t x‖ ≤ E L x := by
    apply (cut b hb t ht'.1 x).trans
    exact mono x (add_nonneg ht'.1 hb.le) hl.le (by
      have hlt := ht'.2
      dsimp [b] at hlt ⊢
      linarith)
  refine window_propagation (E L) ep (F b) (an b hb) hb hc early
    (fun i : Fin n => (i.val:ℝ)*b) (fun _ => by positivity) ?_
  intro x hx
  by_contra h
  have small (k : ℕ) (hk : k < n) : ‖F b ((k:ℝ)*b) x‖ < c :=
    lt_of_not_ge (fun hge => h ⟨⟨k,hk⟩,hge⟩)
  have bound (k : ℕ) (hk : k ≤ n) : E ((k:ℝ)*b) x ≤ (k:ℝ)*c := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (join b hb _ (by positivity) x).trans
        (add_le_add (ih (by omega)) (small k hk).le)
  have hn' : 0 < n := by exact_mod_cast hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  have hlt : E (((k+1:ℕ):ℝ)*b) x < ((k+1:ℕ):ℝ)*c := by
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact lt_of_le_of_lt (join b hb _ (by positivity) x)
      (add_lt_add_of_le_of_lt (bound k (by omega)) (small k (by omega)))
  have hle := (low x hx).trans (mono x ht.le (ht.trans hcov).le hcov.le)
  have he : ((k+1:ℕ):ℝ)*c = a := mul_div_cancel₀ a hN.ne'
  exact (lt_irrefl a) (by rw [he] at hlt; exact lt_of_le_of_lt hle hlt)

#print axioms all_lengths
end Sampling


/-! Recovery of source profiles, transients and phase. -/
namespace Sampling
open Filter Topology Finset
variable {H P D Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded linear recovery on the full data space exists iff the profile
operator is left invertible. The transient dynamics need not be linear. -/
theorem profile_recovery (obs : H → P → D)
    (Q : D →L[ℝ] Y) (J : Y →L[ℝ] D) (T : P →L[ℝ] Y)
    (limitProfile : ∀ h p, Q (obs h p) = T p)
    (realize : ∀ p, ∃ h, obs h p = J (T p)) :
    (∃ R : D →L[ℝ] P, ∀ h p, R (obs h p) = p) ↔
    (∃ L : Y →L[ℝ] P, ∀ p, L (T p) = p) := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R.comp J, fun p => ?_⟩
    obtain ⟨h, hh⟩ := realize p
    rw [ContinuousLinearMap.comp_apply, ← hh]
    exact hR h p
  · rintro ⟨L, hL⟩
    exact ⟨L.comp Q, fun h p => by rw [ContinuousLinearMap.comp_apply, limitProfile, hL]⟩

theorem profile_noise (T : P →L[ℝ] Y) (L : Y →L[ℝ] P)
    (hl : ∀ p, L (T p) = p) (y : Y) (p : P) :
    ‖L y - p‖ ≤ ‖L‖ * ‖y - T p‖ := by
  simpa only [map_sub, hl] using L.le_opNorm (y - T p)

/-- Geometric transient bound on any suffix. -/
theorem suffix_bound (e : ℕ → ℝ) (n : ℕ) {ρ B : ℝ}
    (hr : 0 ≤ ρ) (hb : 0 ≤ B)
    (step : ∀ k, e (n + k + 1) ≤ ρ * e (n + k) + (1 - ρ) * B) :
    ∀ k, e (n + k) ≤ ρ^k * e n + B := by
  intro k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ]
    have h := mul_le_mul_of_nonneg_left ih hr
    linarith [step k]

/-- Covers disturbances tending to zero without prescribing their rate. -/
theorem decaying_input (e r : ℕ → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (he : ∀ n, 0 ≤ e n)
    (step : ∀ n, e (n+1) ≤ ρ * e n + r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 := half_pos hε
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hr.eventually
    (gt_mem_nhds (show (0:ℝ) < (1-ρ)*(ε/2) from mul_pos (sub_pos.mpr hρ1) hε2)))
  have ht : Tendsto (fun k : ℕ => ρ^k * e n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).mul_const (e n)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε2))
  have hbound := suffix_bound e n hρ hε2.le (fun k =>
    (step (n+k)).trans (add_le_add le_rfl (hn (n+k) (Nat.le_add_right _ _)).le))
  apply eventually_atTop.2
  refine ⟨n+m, fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  have hk : ρ^k * e n < ε / 2 := hm k (by omega)
  linarith [hbound k]

section Transient
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Finite filter certificate with unknown initial state. The filter row
identities are tested on all states. They telescope on every trajectory. -/
theorem finite_filter (m : ℕ) (A : H →L[ℝ] H) (B : P →L[ℝ] H)
    (C : H →L[ℝ] Y) (L : ℕ → Y →L[ℝ] P) (Q : ℕ → H →L[ℝ] P)
    (start : Q 0 = 0) (stop : Q (m+1) = 0)
    (row : ∀ j ≤ m, ∀ v, L j (C v) = Q j v - Q (j+1) (A v))
    (tap : ∀ j ≤ m, ∀ u, Q (j+1) (B u) = if j = 0 then u else 0)
    (x : ℕ → H) (w : ℕ → P) (dyn : ∀ n, x (n+1) = A (x n) + B (w n)) :
    ∑ j ∈ range (m+1), L j (C (x j)) = w 0 := by
  have h : ∀ j ∈ range (m+1), L j (C (x j)) =
      (Q j (x j) - Q (j+1) (x (j+1))) + (if j = 0 then w j else 0) := by
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [row j hj', dyn, map_add, tap j hj']
    abel
  rw [sum_congr rfl h, sum_add_distrib, sum_range_sub']
  simp [start, stop]

/-- Equal observations with unequal sources rule out *every* exact decoder. -/
theorem no_decoder {S Z P : Type*} (M : S → Z) (u : S → P) {a b : S}
    (same : M a = M b) (diff : u a ≠ u b) :
    ¬ ∃ R : Z → P, ∀ x, R (M x) = u x := by
  rintro ⟨R, h⟩
  exact diff ((h a).symm.trans ((congrArg R same).trans (h b)))
end Transient

/-- Real intensity collisions decompose into a signed partition. -/
theorem phaseless_pair (a b : ℝ) :
    |a| = |b| ↔ a - b = 0 ∨ a + b = 0 := by
  rw [abs_eq_abs, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Injectivity on one side of each partition gives recovery up to
a common sign for all signals in a real vector space. -/
theorem phase_partition {I : Type*} (M : P →ₗ[ℝ] (I → ℝ))
    (hc : ∀ S : Set I,
      (∀ w, (∀ i ∈ S, M w i = 0) → w = 0) ∨
      (∀ w, (∀ i ∉ S, M w i = 0) → w = 0))
    (x y : P) (h : ∀ i, |M x i| = |M y i|) : x = y ∨ x = -y := by
  let S := {i | M x i - M y i = 0}
  rcases hc S with hS | hS
  · left
    apply sub_eq_zero.mp
    apply hS
    intro i hi
    rw [map_sub]
    exact hi
  · right
    apply eq_neg_of_add_eq_zero_left
    apply hS
    intro i hi
    rw [map_add]
    exact ((phaseless_pair _ _).mp (h i)).resolve_left hi

#print axioms profile_recovery
#print axioms profile_noise
#print axioms suffix_bound
#print axioms decaying_input
#print axioms finite_filter
#print axioms no_decoder
#print axioms phaseless_pair
#print axioms phase_partition
end Sampling

namespace Sampling
/-- Complement property with a target map. The parameter is allowed to
contain an unobserved nuisance such as the initial state. -/
theorem target_phase_iff {X W I : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup W] [Module ℝ W] (M : X →ₗ[ℝ] (I → ℝ)) (P : X →ₗ[ℝ] W) :
    (∀ x y, (∀ i, |M x i| = |M y i|) → P x = P y ∨ P x = -P y) ↔
    (∀ S : Set I,
      (∀ u, (∀ i ∈ S, M u i = 0) → P u = 0) ∨
      (∀ v, (∀ i ∉ S, M v i = 0) → P v = 0)) := by
  constructor
  · intro h S
    by_cases hS : ∀ u, (∀ i ∈ S, M u i = 0) → P u = 0
    · exact Or.inl hS
    rw [not_forall] at hS
    obtain ⟨u, bad⟩ := hS
    obtain ⟨hu, hpu⟩ := Classical.not_imp.mp bad
    refine Or.inr (fun v hv => ?_)
    have he : ∀ i, |M (v+u) i| = |M (v-u) i| := by
      intro i
      rw [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
      by_cases hi : i ∈ S
      · simp [hu i hi]
      · simp [hv i hi]
    have hz (z : W) (hh : z + z = 0) : z = 0 := by
      have ht : (2:ℝ) • z = 0 := by rw [two_smul, hh]
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    rcases h _ _ he with hp | hp
    · rw [map_add, map_sub] at hp
      have h0 : P u + P u = 0 := by
        calc
          _ = (P v + P u) - (P v - P u) := by abel
          _ = 0 := sub_eq_zero.mpr hp
      exact (hpu (hz _ h0)).elim
    · rw [map_add, map_sub] at hp
      apply hz
      calc
        _ = (P v + P u) + (P v - P u) := by abel
        _ = 0 := by rw [hp, neg_add_cancel]
  · intro h x y he
    let S := {i | M x i - M y i = 0}
    rcases h S with hs | hs
    · left
      rw [← sub_eq_zero, ← map_sub]
      apply hs
      intro i hi
      rw [map_sub]
      exact hi
    · right
      rw [← add_eq_zero_iff_eq_neg, ← map_add]
      apply hs
      intro i hi
      rw [map_add]
      exact ((phaseless_pair _ _).mp (he i)).resolve_left hi

#print axioms target_phase_iff
end Sampling


/-! A local identifiability and stability estimate for predictive sampling.
The data y are the first residuals, so that the noise radius is 2σ.
The error D controls the variation of the integrated background on a block. -/
namespace Sampling

variable {I V : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup V]

theorem burst_stability
    (S T : Finset I) (hs : S.card + T.card < Fintype.card I)
    (y b b' u u' : I → V) (D ε : ℝ)
    (su : ∀ i, i ∉ S → u i = 0) (sv : ∀ i, i ∉ T → u' i = 0)
    (db : ∀ i j, ‖b i - b j‖ ≤ D) (db' : ∀ i j, ‖b' i - b' j‖ ≤ D)
    (fit : ∀ i, ‖y i - b i - u i‖ ≤ ε)
    (fit' : ∀ i, ‖y i - b' i - u' i‖ ≤ ε) :
    ∀ i, ‖u i - u' i‖ ≤ 2 * D + 4 * ε := by
  have hx : ∃ j : I, j ∉ S ∪ T := by
    by_contra h
    have hle : (Finset.univ : Finset I) ⊆ S ∪ T := by
      intro j _
      by_contra hn
      exact h ⟨j,hn⟩
    have hcard := (Finset.card_le_card hle).trans (Finset.card_union_le S T)
    rw [Finset.card_univ] at hcard
    exact hs.not_ge hcard
  obtain ⟨j,hj⟩ := hx
  have j1 := su j (fun hjS => hj (Finset.mem_union.mpr (.inl hjS)))
  have j2 := sv j (fun hjT => hj (Finset.mem_union.mpr (.inr hjT)))
  have er (i : I) : ‖(u i - u' i) + (b i - b' i)‖ ≤ ε + ε := by
    rw [show (u i - u' i) + (b i - b' i) =
      (y i - b' i - u' i) - (y i - b i - u i) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (fit' i) (fit i))
  have h0 := er j
  rw [j1, j2, sub_zero, zero_add] at h0
  intro i
  have h1 : ‖b i - b' i‖ ≤ D + (ε + ε) + D := by
    rw [show b i - b' i = ((b i - b j) + (b j - b' j)) + (b' j - b' i) by abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (db i j) h0)) (db' j i))
  have h2 := norm_sub_le ((u i - u' i) + (b i - b' i)) (b i - b' i)
  rw [add_sub_cancel_right] at h2
  linarith [er i]

/-- Two different burst trains have identical observations when the clean
background can carry their difference. This also covers nonconstant ramps. -/
theorem alternating_collision (a z : ℕ → V) (even : ℕ → Prop) [DecidablePred even]
    (hz : ∀ n, z (n+1) = z n + a n) (x₁ x₂ : ℕ → V)
    (h0 : x₁ 0 = x₂ 0)
    (h1 : ∀ n, x₁ (n+1) = x₁ n + (if even n then a n else 0))
    (h2 : ∀ n, x₂ (n+1) = x₂ n + (z (n+1) - z n) +
          (if even n then 0 else -a n)) : ∀ n, x₁ n = x₂ n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h1, h2, ih, hz]
    by_cases h : even n <;> simp [h]

/-- A two-moment residual estimate for a single isolated node. -/
theorem phase_residual {K : Type*} [NormedField K] (a z m₁ m₂ : K)
    (hu : ‖z‖ = 1) {ε : ℝ} (h1 : ‖m₁ - a*z‖ ≤ ε) (h2 : ‖m₂ - a*z*z‖ ≤ ε) :
    ‖m₂ - z*m₁‖ ≤ ε + ε := by
  rw [show m₂ - z*m₁ = (m₂ - a*z*z) - z*(m₁ - a*z) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, hu, one_mul]
  exact add_le_add h2 h1

#print axioms burst_stability
#print axioms alternating_collision
#print axioms phase_residual
end Sampling

/-! Sampled identification. The sensor C can be taken as a coordinate
projection on the generalized eigenspace into a common ambient space. -/
namespace Sampling
open Finset

/-- One primary block. The first nonzero term of a polynomial at λ
has degree r. After scalar normalization its evaluation is N^r (1 + N W). -/
theorem visible_order {R : Type*} [Ring R] (C N W : R) (nil : IsNilpotent N)
    (comm : Commute N W) (h r : ℕ)
    (stop : C * N^h = 0) (minimal : ∀ k < h, C * N^k ≠ 0) :
    C * (N^r * (1 + N*W)) = 0 ↔ h ≤ r := by
  have hu : IsUnit (1 + N*W) := by
    apply IsNilpotent.isUnit_one_add
    obtain ⟨n,hn⟩ := nil
    exact ⟨n, by rw [comm.mul_pow, hn, zero_mul]⟩
  rw [← mul_assoc, hu.mul_left_eq_zero]
  constructor
  · intro hz
    exact le_of_not_gt (fun lt => minimal r lt hz)
  · intro hr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, ← mul_assoc, stop, zero_mul]

/-- A recurrence of order r propagates a zero prefix. -/
theorem zero_prefix {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (r : ℕ) (a : ℕ → K) (y : ℕ → V)
    (recurs : ∀ n, y (n+r) = ∑ i ∈ range r, a i • y (n+i))
    (prefix0 : ∀ i < r, y i = 0) : ∀ k, y k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < r
    · exact prefix0 k hk
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    rw [Nat.add_comm] at hn
    rw [hn, recurs]
    apply sum_eq_zero
    intro i hi
    rw [ih (n+i) (hn ▸ Nat.add_lt_add_left (mem_range.mp hi) n), smul_zero]

/-- For two clocks, vanishing on one rectangle forces vanishing on
the entire nonnegative lattice of mixed sampling times. -/
theorem rectangle {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (r s : ℕ) (a b : ℕ → K) (y : ℕ → ℕ → V)
    (hrow : ∀ m n, y (n+r) m = ∑ i ∈ range r, a i • y (n+i) m)
    (hcol : ∀ n m, y n (m+s) = ∑ i ∈ range s, b i • y n (m+i))
    (init : ∀ i < r, ∀ j < s, y i j = 0) : ∀ n m, y n m = 0 := by
  have htop : ∀ m < s, ∀ n, y n m = 0 := fun m hm =>
    zero_prefix r a (fun n => y n m) (hrow m) (fun i hi => init i hi m hm)
  exact fun n => zero_prefix s b (y n) (hcol n) (fun m hm => htop m hm n)

open Complex
/-- The clock hypothesis is the integer-relation form of irrational ratio. -/
theorem two_clocks {h k z w : ℂ} (hne : h ≠ 0)
    (indep : ∀ m n : ℤ, (m : ℂ)*k = (n : ℂ)*h → m = 0)
    (a : exp (h*z) = exp (h*w)) (b : exp (k*z) = exp (k*w)) : z = w := by
  obtain ⟨m,hm⟩ := exp_eq_exp_iff_exists_int.mp a
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp b
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hz : (m : ℂ) * k = (n : ℂ) * h := by
    apply mul_right_cancel₀ hp
    calc
      _ = (h*z - h*w)*k := by rw [hm]; ring
      _ = (k*z - k*w)*h := by ring
      _ = _ := by rw [hn]; ring
  have h0 := indep m n hz
  rw [h0, Int.cast_zero, zero_mul, add_zero] at hm
  exact mul_left_cancel₀ hne hm

#print axioms visible_order
#print axioms zero_prefix
#print axioms rectangle
#print axioms two_clocks
end Sampling

/-! Identification from known probes, and a transient ambiguity. -/
namespace Sampling
open Set

section Dynamics
variable {Time X Y : Type*} [Add Time] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y]

/-- With a dense set of calibrated probes, an observable evolution is
uniquely determined by all its observed trajectories. -/
theorem dense_probe_uniqueness (T U : Time → X → X) (C : X → Y)
    (hT : ∀ s t x, T s (T t x) = T (s+t) x)
    (hU : ∀ s t x, U s (U t x) = U (s+t) x)
    (ct : ∀ t, Continuous (C ∘ T t)) (cu : ∀ t, Continuous (C ∘ U t))
    (obs : ∀ x y, (∀ s, C (T s x) = C (T s y)) → x = y)
    (P : Set X) (hd : Dense P) (heq : ∀ s, EqOn (C ∘ T s) (C ∘ U s) P) :
    T = U := by
  have ha (s : Time) (x : X) : C (T s x) = C (U s x) :=
    congrFun (Continuous.ext_on hd (ct s) (cu s) (heq s)) x
  funext t x
  apply obs
  intro s
  rw [hT, ha (s+t) x, ha s (U t x), hU]

/-- A change of coordinates that preserves the probes and the sensors
preserves the data. Under observability a nonidentity change cannot commute
with the original dynamics. -/
theorem hidden_similarity {Time X Y : Type*} (T : Time → X → X) (C : X → Y)
    (S : X ≃ X) (P : Set X) (hp : ∀ x ∈ P, S x = x)
    (hc : ∀ x, C (S x) = C x) (hne : ∃ x, S x ≠ x)
    (obs : ∀ x y, (∀ t, C (T t x) = C (T t y)) → x = y) :
    let U := fun t x => S (T t (S.symm x))
    (∀ t, ∀ x ∈ P, C (U t x) = C (T t x)) ∧ U ≠ T := by
  dsimp only
  constructor
  · intro t x hx
    have hi : S.symm x = x := S.symm_apply_eq.mpr (hp x hx).symm
    rw [hi, hc]
  · intro heq
    obtain ⟨x,hx⟩ := hne
    apply hx
    apply obs
    intro t
    have he := congrFun (congrFun heq t) (S x)
    simp only [Equiv.symm_apply_apply] at he
    rw [← he, hc]
end Dynamics

/-- In the two-state example A(a,b) = (b,0), B(w) = (w,0), C(a,b) = a,
one unmeasured initial component exactly cancels the first input. -/
theorem transient_ambiguity :
    ¬ ∃ R : (ℕ → ℝ) → ℝ, ∀ (x : ℕ → ℝ × ℝ) (w : ℕ → ℝ),
      (∀ n, x (n+1) = ((x n).2 + w n, 0)) →
      (∀ n, 0 < n → w n = 0) → R (fun n => (x n).1) = w 0 := by
  rintro ⟨R, hR⟩
  have ha : R (fun _ => 0) = 0 :=
    hR (fun _ => (0,0)) (fun _ => 0) (by simp) (by simp)
  have hb : R (fun _ => 0) = -1 := by
    apply hR (fun n => (0, if n = 0 then 1 else 0)) (fun n => if n = 0 then -1 else 0)
    · intro n
      by_cases hz : n = 0 <;> simp [hz]
    · intro n hn
      simp [hn.ne']
  linarith

#print axioms dense_probe_uniqueness
#print axioms hidden_similarity
#print axioms transient_ambiguity
end Sampling

namespace Sampling
/-! A uniform source criterion independent of the clock, with nuisance
parameters included in the domain of admissible models. -/
section Joint
variable {X Y W : Type*} [MetricSpace Y] [MetricSpace W]

/-- Exact Lipschitz recovery on the attainable data. This statement also
applies to the quotient metric on signals modulo their common phase. -/
theorem stable_on_image (F : X → Y) (P : X → W) (K : ℝ) :
    (∀ x x', dist (P x) (P x') ≤ K * dist (F x) (F x')) ↔
    ∃ R : Set.range F → W, (∀ x, R ⟨F x, Set.mem_range_self x⟩ = P x) ∧
      ∀ a b, dist (R a) (R b) ≤ K * dist a.val b.val := by
  constructor
  · intro h
    have pick : ∀ y : Set.range F, ∃ x, F x = y.val := fun y => y.property
    choose g hg using pick
    refine ⟨fun y => P (g y), ?_, ?_⟩
    · intro x
      let y : Set.range F := ⟨F x, Set.mem_range_self x⟩
      have h' := h (g y) x
      rw [show F (g y) = F x from hg y, dist_self, mul_zero] at h'
      exact dist_le_zero.mp h'
    · intro a b
      simpa only [hg] using h (g a) (g b)
  · rintro ⟨R,hr,hl⟩ x z
    simpa only [hr] using hl ⟨F x, Set.mem_range_self x⟩ ⟨F z, Set.mem_range_self z⟩

theorem feasible_pair_error (F : X → Y) (P : X → W) {K ε : ℝ}
    (hK : 0 ≤ K) (h : ∀ x x', dist (P x) (P x') ≤ K * dist (F x) (F x'))
    {x z : X} {y : Y} (hx : dist (F x) y ≤ ε) (hz : dist (F z) y ≤ ε) :
    dist (P x) (P z) ≤ 2*K*ε := by
  have ht : dist (F x) (F z) ≤ ε+ε := (dist_triangle_right _ _ _).trans (add_le_add hx hz)
  exact (h x z).trans ((mul_le_mul_of_nonneg_left ht hK).trans (by linarith))

/-- A two-point lower bound for every decoder of noisy data. -/
theorem two_point_bound {Y : Type*} (P : X → W) (R : Y → W) (x z : X) (y : Y) :
    dist (P x) (P z) / 2 ≤ max (dist (P x) (R y)) (dist (P z) (R y)) := by
  have h := dist_triangle_right (P x) (P z) (R y)
  linarith [le_max_left (dist (P x) (R y)) (dist (P z) (R y)),
    le_max_right (dist (P x) (R y)) (dist (P z) (R y))]
end Joint

#print axioms stable_on_image
#print axioms feasible_pair_error
#print axioms two_point_bound
end Sampling

end SamplingResults

section ExtensionsResults

/-!
Additional results for the IWOTA survey. The variable J stores the observation
operators in one ambient space (extend by zero). The cocycle is equality of
squared norms, not equality of the operators. In the integral application,
U is the adjoint evolution. All spaces here may be real restrictions.
-/
namespace Sampling
open Set Finset

section Window
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem analytic_observation (J : ℝ → X →L[ℝ] Y) (U : ℝ → X →L[ℝ] X)
    (an : AnalyticOnNhd ℝ U (Ioi 0))
    (zero : ∀ x, J 0 x = 0)
    (energy : ∀ s ≥ 0, ∀ b ≥ 0, ∀ x,
      ‖J (s+b) x‖ ^ 2 = ‖J s x‖ ^ 2 + ‖J b (U s x)‖ ^ 2)
    {T a : ℝ} (ht : 0 < T) (ha : 0 < a)
    (low : ∀ x : X, a * ‖x‖ ≤ ‖J T x‖)
    (L : ℝ) (hl : 0 < L) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ x : X, δ * ‖x‖ ≤ ‖J L x‖ ∧ ‖J L x‖ ≤ B * ‖x‖ := by
  let F := fun (b s : ℝ) => (J b).comp (U s)
  have fan (b : ℝ) (_ : 0 < b) : AnalyticOnNhd ℝ (F b) (Ioi 0) := by
    let q := ContinuousLinearMap.compL ℝ X X Y (J b)
    exact fun t h => (q.analyticAt _).comp (an t h)
  have mono (x : X) : MonotoneOn (fun t => ‖J t x‖) (Ici (0:ℝ)) := by
    intro s hs t _ hst
    have h := energy s hs (t-s) (sub_nonneg.mpr hst) x
    rw [add_sub_cancel] at h
    dsimp
    nlinarith [norm_nonneg (J t x), norm_nonneg (J s x), sq_nonneg ‖J (t-s) (U s x)‖]
  have cut (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : 0 ≤ s) (x : X) :
      ‖F b s x‖ ≤ ‖J (s+b) x‖ := by
    change ‖J b (U s x)‖ ≤ _
    nlinarith [energy s hs b hb.le x, norm_nonneg (J (s+b) x),
      norm_nonneg (J b (U s x)), sq_nonneg ‖J s x‖]
  have join (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : 0 ≤ s) (x : X) :
      ‖J (s+b) x‖ ≤ ‖J s x‖ + ‖F b s x‖ := by
    change _ ≤ _ + ‖J b (U s x)‖
    nlinarith [energy s hs b hb.le x, norm_nonneg (J s x), norm_nonneg (J b (U s x)),
      norm_nonneg (J (s+b) x), mul_nonneg (norm_nonneg (J s x)) (norm_nonneg (J b (U s x)))]
  obtain ⟨δ,hd,hδ⟩ := all_lengths (fun t x => ‖J t x‖) F mono
    (by intro x; simp [zero]) cut join fan ht ha
    (fun x hx => by simpa only [hx, mul_one] using low x) L hl
  refine ⟨δ, ‖J L‖ + 1, hd, by positivity, fun x => ⟨?_, ?_⟩⟩
  · by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have hy : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have h := hδ _ hy
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      ← div_eq_inv_mul] at h
    exact (le_div_iff₀ hn).mp h
  · exact ((J L).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
#print axioms analytic_observation
end Window

section Observability
variable {Time X Y : Type*} [Add Time] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The second sufficient condition in the semigroup identification theorem.
The set P already contains all linear combinations of calibrated probes. -/
theorem reachable_uniqueness (T U : Time → X →L[ℝ] X) (C : X → Y)
    (hT : ∀ s t x, T s (T t x) = T (s+t) x)
    (hU : ∀ s t x, U s (U t x) = U (s+t) x)

    (inj : Function.Injective C) (P : Set X)
    (reach : ∀ f g : X →L[ℝ] X,
      (∀ t, ∀ x ∈ P, f (T t x) = g (T t x)) → f = g)
    (heq : ∀ s, EqOn (C ∘ T s) (C ∘ U s) P) : T = U := by
  have h (s : Time) (x : X) (hx : x ∈ P) : T s x = U s x := inj (heq s hx)
  funext s
  apply reach
  intro t x hx
  rw [hT, h t x hx, hU, h _ x hx]

#print axioms reachable_uniqueness
end Observability

end Sampling


open MeasureTheory
namespace Sampling
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Integral version. q is the instantaneous energy as a function of the
adjoint state. The maps J model the bounded L² analyses, extended by zero.
Only their representations are assumed. Translation, concatenation and
both final frame bounds are proved here. -/
theorem integral_window (q : X → ℝ) (U : ℝ → X →L[ℝ] X)
    (J : ℝ → X →L[ℝ] Y)
    (semigroup : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, U (s+t) x = U t (U s x))
    (an : AnalyticOnNhd ℝ U (Set.Ioi 0))
    (integrable : ∀ x, ∀ a ≥ 0, ∀ b ≥ a,
      IntervalIntegrable (fun t => q (U t x)) volume a b)
    (rep : ∀ b ≥ 0, ∀ x, ‖J b x‖^2 = ∫ t in (0:ℝ)..b, q (U t x))
    {T a : ℝ} (ht : 0 < T) (ha : 0 < a)
    (low : ∀ x, a^2 * ‖x‖^2 ≤ ∫ t in (0:ℝ)..T, q (U t x))
    (L : ℝ) (hl : 0 < L) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ x, δ * ‖x‖^2 ≤ (∫ t in (0:ℝ)..L, q (U t x)) ∧
      (∫ t in (0:ℝ)..L, q (U t x)) ≤ B * ‖x‖^2 := by
  have zero (x : X) : J 0 x = 0 := by
    have hz := rep 0 le_rfl x
    rw [intervalIntegral.integral_same] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have energy (s : ℝ) (hs : 0 ≤ s) (b : ℝ) (hb : 0 ≤ b) (x : X) :
      ‖J (s+b) x‖ ^ 2 = ‖J s x‖ ^ 2 + ‖J b (U s x)‖ ^ 2 := by
    rw [rep _ (add_nonneg hs hb), rep _ hs, rep _ hb]
    have hx : (∫ t in (0:ℝ)..b, q (U t (U s x))) =
        (∫ t in (0:ℝ)..b, q (U (s+t) x)) := by
      apply intervalIntegral.integral_congr
      intro t h
      rw [Set.uIcc_of_le hb] at h
      exact congrArg q (semigroup s hs t h.1 x).symm
    rw [hx, intervalIntegral.integral_comp_add_left (fun t => q (U t x)) s, add_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (integrable x 0 le_rfl s hs) (integrable x s hs (s+b) (by linarith))).symm
  have hlo (x : X) : a * ‖x‖ ≤ ‖J T x‖ := by
    have he := low x
    rw [← rep _ ht.le, ← mul_pow] at he
    exact le_of_sq_le_sq he (norm_nonneg _)
  obtain ⟨d,B,hd,hB,h⟩ := analytic_observation J U an zero energy ht ha hlo L hl
  refine ⟨d^2,B^2,by positivity,by positivity,fun x => ?_⟩
  rw [← rep _ hl.le, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) (h x).1 2,
    pow_le_pow_left₀ (norm_nonneg _) (h x).2 2⟩
#print axioms integral_window
end Sampling

end ExtensionsResults

section WindowsResults

open MeasureTheory Set
namespace Sampling
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuous observation curves on a finite interval define a bounded map to
the ambient L² space, with zero extension. -/
theorem realize_analysis (F : ℝ → X →L[ℝ] Y) (hf : Continuous F)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ J : X →L[ℝ] Lp Y 2 (volume : Measure ℝ),
      ∀ x, ‖J x‖^2 = ∫ t in (0:ℝ)..b, ‖F t x‖^2 := by
  let g := fun x : X => (Ioc 0 b).indicator (fun t => F t x)
  have hc (x : X) : Continuous (fun t => F t x) := hf.clm_apply continuous_const
  have hi (x : X) : IntervalIntegrable (fun t => ‖F t x‖^2) volume 0 b :=
    ((hc x).norm.pow 2).intervalIntegrable _ _
  have hg (x : X) : MemLp (g x) 2 volume := by
    rw [show g x = (Ioc 0 b).indicator (fun t => F t x) from rfl,
      memLp_indicator_iff_restrict measurableSet_Ioc]
    exact (memLp_two_iff_integrable_sq_norm (hc x).aestronglyMeasurable).mpr (hi x).1
  let J : X →ₗ[ℝ] Lp Y 2 (volume : Measure ℝ) := {
    toFun := fun x => (hg x).toLp (g x)
    map_add' := by
      intro x y
      have he : g (x+y) = g x + g y := by
        ext t
        by_cases ht : t ∈ Ioc 0 b <;> simp [g, ht]
      exact (MemLp.toLp_congr (hg (x+y)) ((hg x).add (hg y)) (Filter.EventuallyEq.of_eq he)).trans
        (MemLp.toLp_add (hg x) (hg y))
    map_smul' := by
      intro r x
      have he : g (r • x) = r • g x := by
        ext t
        by_cases ht : t ∈ Ioc 0 b <;> simp [g, ht]
      exact (MemLp.toLp_congr (hg (r • x)) ((hg x).const_smul r)
        (Filter.EventuallyEq.of_eq he)).trans (MemLp.toLp_const_smul r (hg x)) }
  have rep (x : X) : ‖J x‖^2 = ∫ t in (0:ℝ)..b, ‖F t x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hb,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    have he : ⇑(J x) =ᵐ[volume] g x := (hg x).coeFn_toLp
    filter_upwards [he] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
    by_cases hu : t ∈ Ioc 0 b <;> simp [g, hu]
  have hbdd : BddAbove ((fun t => ‖F t‖) '' Icc (0:ℝ) b) :=
    (isCompact_Icc.image_of_continuousOn hf.norm.continuousOn).bddAbove
  obtain ⟨M,hM'⟩ := hbdd
  have hM (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) : ‖F t‖ ≤ M := hM' ⟨t,ht,rfl⟩
  have bd (x : X) : ‖J x‖ ≤ (Real.sqrt b * |M|) * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rep, mul_pow, mul_pow, Real.sq_sqrt hb, sq_abs]
    calc
      _ ≤ ∫ _ in (0:ℝ)..b, (M * ‖x‖)^2 := by
        apply intervalIntegral.integral_mono_on hb (hi x) intervalIntegrable_const
        intro t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (((F t).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))) 2
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact ⟨J.mkContinuous _ bd, rep⟩
#print axioms realize_analysis

variable [CompleteSpace X]

/-- Exact observability for every finite positive duration when the generator
and observation operator are bounded. No observation-map axioms are needed. -/
theorem exponential_window (B : X →L[ℝ] X) (C : X →L[ℝ] Y)
    {T a : ℝ} (ht : 0 < T) (ha : 0 < a)
    (low : ∀ x, a^2 * ‖x‖^2 ≤ ∫ t in (0:ℝ)..T, ‖C (NormedSpace.exp (t • B) x)‖^2)
    (L : ℝ) (hl : 0 < L) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ x,
      δ * ‖x‖^2 ≤ (∫ t in (0:ℝ)..L, ‖C (NormedSpace.exp (t • B) x)‖^2) ∧
      (∫ t in (0:ℝ)..L, ‖C (NormedSpace.exp (t • B) x)‖^2) ≤ M * ‖x‖^2 := by
  let U := fun t : ℝ => NormedSpace.exp (t • B)
  have an (t : ℝ) : AnalyticAt ℝ U t := by
    let f := (ContinuousLinearMap.id ℝ ℝ).smulRight B
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) (f t)).comp (f.analyticAt t)
  have sem (s : ℝ) (_ : 0 ≤ s) (t : ℝ) (_ : 0 ≤ t) (x : X) :
      U (s+t) x = U t (U s x) := by
    have hc : Commute (t • B) (s • B) := ((Commute.refl B).smul_left t).smul_right s
    unfold U
    rw [add_comm s t, add_smul, NormedSpace.exp_add_of_commute_of_mem_ball hc
      ((NormedSpace.expSeries_radius_eq_top ℝ (X →L[ℝ] X)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (X →L[ℝ] X)).symm ▸ edist_lt_top _ _)]
    rfl
  let F := fun t => C.comp (U t)
  have hf : Continuous F :=
    (ContinuousLinearMap.compL ℝ X X Y C).continuous.comp
      (continuous_iff_continuousAt.mpr (fun t => (an t).continuousAt))
  have hJ (b : ℝ) := realize_analysis F hf (max b 0) (le_max_right b 0)
  choose J rep using hJ
  apply integral_window (fun x => ‖C x‖^2) U J sem (fun t _ => an t) _ _ ht ha low L hl
  · intro x u _ v _
    exact ((hf.clm_apply (continuous_const (y := x))).norm.pow 2).intervalIntegrable _ _
  · intro b hb x
    simpa only [max_eq_left hb] using rep b x
#print axioms exponential_window
end Sampling

end WindowsResults

section EstimatesResults

namespace Sampling
open Finset

/-- An arbitrary scalar estimate at a fixed bin on zero data must pay
D+2e. In each alternative the exceptional bin is the only allowed impulse.
The proof gives witnesses, including the cases D=0 and e=0. -/
theorem scalar_lower {I : Type*} [DecidableEq I] (j : I) (D e : ℝ)
    (hd : 0 ≤ D) (he : 0 ≤ e) (estimate : ℝ) :
    ∃ b u : I → ℝ, (∀ i, i ≠ j → u i = 0) ∧
      (∀ i k, |b i - b k| ≤ D) ∧ (∀ i, |0 - b i - u i| ≤ e) ∧
      D + 2*e ≤ |estimate - u j| := by
  let s : ℝ := if 0 ≤ estimate then 1 else -1
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  refine ⟨fun i => s * (if i = j then D+e else e),
    fun i => if i = j then -s*(D+2*e) else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro i k
    rw [← mul_sub, abs_mul, hs, one_mul]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · intro i
    dsimp only
    by_cases hi : i = j
    · rw [if_pos hi, if_pos hi, show 0-s*(D+e) - -s*(D+2*e) = s*e by ring,
        abs_mul, hs, one_mul, abs_of_nonneg he]
    · rw [if_neg hi, if_neg hi, sub_zero, zero_sub, abs_neg, abs_mul, hs, one_mul,
        abs_of_nonneg he]
  · dsimp only
    rw [if_pos rfl]
    unfold s
    split
    · exact le_trans (by linarith : D + 2 * e ≤ estimate - -(1:ℝ) * (D+2*e)) (le_abs_self _)
    · exact le_trans (by linarith : D + 2 * e ≤ -(estimate - -(-1:ℝ) * (D+2*e)))
        (neg_le_abs _)
#print axioms scalar_lower

/-- The ratio in the hybrid moment estimator, including a proof that the
denominator cannot vanish at the stated signal level. -/
theorem moment_ratio {K : Type*} [NormedField K] (a z m₁ m₂ : K)
    (hu : ‖z‖ = 1) {ε : ℝ} (h1 : ‖m₁ - a*z‖ ≤ ε) (h2 : ‖m₂ - a*z*z‖ ≤ ε)
    (sig : ε < ‖a‖) : m₁ ≠ 0 ∧ ‖m₂ / m₁ - z‖ ≤ (ε + ε) / (‖a‖ - ε) := by
  have hl := norm_le_norm_sub_add (a*z) m₁
  rw [norm_sub_rev, norm_mul, hu, mul_one] at hl
  have hb : ‖a‖ - ε ≤ ‖m₁‖ := by linarith
  have hp := sub_pos.mpr sig
  have hn : m₁ ≠ 0 := norm_pos_iff.mp (hp.trans_le hb)
  refine ⟨hn, ?_⟩
  rw [div_sub' hn, mul_comm m₁ z, norm_div]
  exact div_le_div₀ (add_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h1))
    (phase_residual a z m₁ m₂ hu h1 h2) hp hb
#print axioms moment_ratio

/-- Any sequence with an order-r recursion admits a finite test for
all proposed annihilators, regardless of the candidate's degree. -/
theorem recurrence_test {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (r m : ℕ) (a b : ℕ → K) (y : ℕ → V)
    (recurs : ∀ n, y (n+r) = ∑ i ∈ range r, a i • y (n+i)) :
    (∀ n < r, (∑ j ∈ range (m+1), b j • y (n+j)) = 0) ↔
    (∀ n, (∑ j ∈ range (m+1), b j • y (n+j)) = 0) := by
  refine ⟨?_, fun h n _ => h n⟩
  apply zero_prefix r a (fun n => ∑ j ∈ range (m+1), b j • y (n+j))
  intro n
  simp_rw [show ∀ j, n+r+j = n+j+r from fun j => by omega, recurs, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [smul_comm, show n+j+i = n+i+j by omega]
#print axioms recurrence_test

/-- Scalar identity underlying the *sharp* target phase stability test. -/
theorem magnitude_min (u v : ℝ) :
    (|u| - |v|)^2 = min ((u-v)^2) ((u+v)^2) := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, min_eq_left (by nlinarith)]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, min_eq_left (by nlinarith)]
    ring
#print axioms magnitude_min

section Phase
variable {X W I : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] [DecidableEq I]

/-- The sharp squared stability inequality is equivalent to a family
of linear sign-partition inequalities, at the very same constant A. -/
theorem phase_stability_iff (M : X →ₗ[ℝ] (I → ℝ)) (P : X →ₗ[ℝ] W) (A : ℝ) :
    (∀ x y, A * min (‖P (x-y)‖^2) (‖P (x+y)‖^2) ≤
      ∑ i, (|M x i| - |M y i|)^2) ↔
    (∀ u v (S : Finset I), A * min (‖P u‖^2) (‖P v‖^2) ≤
      ∑ i, if i ∈ S then (M u i)^2 else (M v i)^2) := by
  classical
  have eq (x y : X) (i : I) :
      (|M x i| - |M y i|)^2 = min ((M (x-y) i)^2) ((M (x+y) i)^2) := by
    rw [magnitude_min, map_sub, map_add, Pi.add_apply, Pi.sub_apply]
  constructor
  · intro h u v S
    let x := (2:ℝ)⁻¹ • (v+u)
    let y := (2:ℝ)⁻¹ • (v-u)
    have h1 : x-y = u := by
      unfold x y
      rw [← smul_sub, show v+u-(v-u) = (2:ℝ) • u by rw [two_smul]; abel,
        inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have h2 : x+y = v := by
      unfold x y
      rw [← smul_add, show v+u+(v-u) = (2:ℝ) • v by rw [two_smul]; abel,
        inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have hm := h x y
    rw [h1,h2] at hm
    apply hm.trans
    apply sum_le_sum
    intro i _
    rw [eq,h1,h2]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro h x y
    let S := univ.filter fun i => (M (x-y) i)^2 ≤ (M (x+y) i)^2
    apply (h (x-y) (x+y) S).trans
    apply sum_le_sum
    intro i _
    rw [eq]
    simp only [S, mem_filter, mem_univ, true_and]
    split
    · next hle => rw [min_eq_left hle]
    · next hlt => rw [min_eq_right (le_of_not_ge hlt)]
#print axioms phase_stability_iff
end Phase
end Sampling



namespace Sampling

/-- Real feasible coordinates of diameter at most 2R always have a
single estimate of error at most R, even when endpoints are not attained. -/
theorem scalar_upper (S : Set ℝ) (ne : S.Nonempty) (R : ℝ)
    (diam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 2*R) :
    ∃ z : ℝ, ∀ u ∈ S, |z-u| ≤ R := by
  obtain ⟨u,hu⟩ := ne
  have bd : BddAbove S :=
    ⟨u+2*R, fun v hv => by linarith [(abs_le.mp (diam v hv u hu)).2]⟩
  refine ⟨sSup S - R, ?_⟩
  intro v hv
  have hi : sSup S ≤ v + 2*R := by
    apply csSup_le ⟨v,hv⟩
    intro w hw
    linarith [(abs_le.mp (diam w hw v hv)).2]
  have lo := le_csSup bd hv
  rw [abs_le]
  constructor <;> linarith
#print axioms scalar_upper

/-- Higher differences double the worst-case noise at each step.
No extension beyond the measured prefix is used in the inductive proof. -/
theorem noise_difference {V : Type*} [NormedAddCommGroup V]
    (u : ℕ → ℕ → V) (ε : ℝ) (initial : ∀ i, ‖u 0 i‖ ≤ ε)
    (step : ∀ k i, u (k+1) i = u k (i+1) - u k i) :
    ∀ k i, ‖u k i‖ ≤ 2^k * ε := by
  intro k
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    intro i
    rw [step, pow_succ]
    apply (norm_sub_le _ _).trans
    linarith [ih (i+1), ih i]
#print axioms noise_difference
end Sampling

end EstimatesResults

section ProfilesResults

namespace Sampling

open scoped NNReal
open Filter Topology
variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Nonlinear target inversion by iteration. Here L is the instantaneous
left inverse after shifting the data, and E is the feedback on profiles. -/
theorem nonlinear_decoder (M : P → Y) (L : Y →L[ℝ] P) (E : P → P)
    (q : ℝ≥0) (hq : q < 1) (small : LipschitzWith q E)
    (model : ∀ p, L (M p) = p + E p) :
    ∃ R : Y → P, (∀ p, R (M p) = p) ∧
      (∀ y z, ‖R y - R z‖ ≤ ‖L‖ * ‖y-z‖ / (1-(q:ℝ))) ∧
      ∀ y p, Tendsto (fun n : ℕ => (fun v => L y - E v)^[n] p) atTop (𝓝 (R y)) := by
  let F : Y → P → P := fun y p => L y - E p
  have hf (y : Y) : ContractingWith q (F y) := by
    refine ⟨hq,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have h := small.dist_le_mul u v
    simpa only [F, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev (E v)] using h
  let R := fun y => ContractingWith.fixedPoint (F y) (hf y)
  refine ⟨R,?_,?_,fun y p => (hf y).tendsto_iterate_fixedPoint p⟩
  · intro p
    symm
    apply (hf (M p)).fixedPoint_unique
    change L (M p) - E p = p
    rw [model,add_sub_cancel_right]
  · intro y z
    rw [← dist_eq_norm]
    refine (hf y).dist_fixedPoint_fixedPoint_of_dist_le' (F z)
      (hf y).fixedPoint_isFixedPt (hf z).fixedPoint_isFixedPt ?_
    intro p
    change dist (L y - E p) (L z - E p) ≤ _
    rw [dist_eq_norm,sub_sub_sub_cancel_right, ← map_sub]
    exact L.le_opNorm (y-z)
#print axioms nonlinear_decoder

/-- Lipschitz dependence of the attracting state on the forcing profile. -/
theorem response_family (F : P → P) (B : Y →L[ℝ] P)
    (ρ : ℝ≥0) (hρ : ρ < 1) (hf : LipschitzWith ρ F) :
    ∃ X : Y → P, (∀ w, X w = F (X w) + B w) ∧
      (∀ w v, ‖X w - X v‖ ≤ ‖B‖ * ‖w-v‖ / (1-(ρ:ℝ))) ∧
      (∀ w p, F p + B w = p → p = X w) := by
  let A := fun w p => F p + B w
  have ha (w : Y) : ContractingWith ρ (A w) := by
    refine ⟨hρ,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    simpa only [A,dist_eq_norm,add_sub_add_right_eq_sub] using hf.dist_le_mul u v
  let X := fun w => ContractingWith.fixedPoint (A w) (ha w)
  refine ⟨X,fun w => (ha w).fixedPoint_isFixedPt.symm,?_,
    fun w p hp => (ha w).fixedPoint_unique hp⟩
  intro w v
  rw [← dist_eq_norm]
  refine (ha w).dist_fixedPoint_fixedPoint_of_dist_le' (A v)
    (ha w).fixedPoint_isFixedPt (ha v).fixedPoint_isFixedPt ?_
  intro p
  change dist (F p + B w) (F p + B v) ≤ _
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← map_sub]
  exact B.le_opNorm (w-v)
#print axioms response_family
end Sampling

end ProfilesResults

section IdentificationResults

/-! Exact identification of strongly continuous semigroups.
Time is the nonnegative real axis. No generator or bounded perturbation
principle is assumed. A reflection and a scalar flow on its fixed splitting
give the two necessary minimality conditions. -/

open scoped NNReal
namespace Sampling

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Evolution (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℝ≥0 → X →L[ℝ] X

structure IsFlow (T : Evolution X) : Prop where
  init : ∀ x, T 0 x = x
  law : ∀ s t x, T (s+t) x = T s (T t x)
  orbit : ∀ x, Continuous (fun t => T t x)

def Identified (T : Evolution X) (C : X →L[ℝ] Y) (D : Set X) : Prop :=
  ∀ U : Evolution X, IsFlow U →
    (∀ t, ∀ d ∈ D, C (U t d) = C (T t d)) → U = T

/-- Totality via continuous real linear functionals. -/
def TotalFamily (D : Set X) : Prop :=
  ∀ f : X →L[ℝ] ℝ, (∀ d ∈ D, f d = 0) → ∀ x, f x = 0

def Observable (T : Evolution X) (C : X →L[ℝ] Y) : Prop :=
  ∀ x, (∀ t, C (T t x) = 0) → x = 0

def orbitsOf (T : Evolution X) (D : Set X) : Set X :=
  {x | ∃ t, ∃ d ∈ D, T t d = x}

theorem total_ext {D : Set X} (ht : TotalFamily D) (F G : X →L[ℝ] Y)
    (he : ∀ d ∈ D, F d = G d) (x : X) : F x = G x := by
  by_contra hn
  have hy := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ (F x - G x) hy
  have h := ht (f.comp (F-G)) (by
    intro d hd
    simp [he d hd]) x
  change f (F x - G x) = 0 at h
  exact hy (hf.symm.trans h)
#print axioms total_ext

variable {T : Evolution X} {C : X →L[ℝ] Y} {D : Set X}

theorem intertwine (h : IsFlow T) (rig : Identified T C D)
    (S R : X →L[ℝ] X) (sr : ∀ x, S (R x) = x) (rs : ∀ x, R (S x) = x)
    (agree : ∀ t, ∀ d ∈ D, C (S (T t (R d))) = C (T t d)) :
    ∀ t x, S (T t x) = T t (S x) := by
  let U : Evolution X := fun t => S.comp ((T t).comp R)
  have hu : IsFlow U := by
    constructor
    · intro x
      change S (T 0 (R x)) = x
      rw [h.init, sr]
    · intro s t x
      change S (T (s+t) (R x)) = S (T s (R (S (T t (R x)))))
      rw [h.law, rs]
    · intro x
      exact S.continuous.comp (h.orbit (R x))
  have e := rig U hu agree
  intro t x
  have f := congrArg (fun V : Evolution X => V t (S x)) e
  change S (T t (R (S x))) = T t (S x) at f
  rwa [rs] at f
#print axioms intertwine

theorem blind_projection (h : IsFlow T) (rig : Identified T C D)
    (P : X →L[ℝ] X) (idem : ∀ x, P (P x) = P x)
    (blind : (∀ t, ∀ d ∈ D, P (T t d) = 0) ∨
      (∀ t x, C (T t (P x)) = 0)) : ∀ x, P x = 0 := by
  let S := ContinuousLinearMap.id ℝ X - (P + P)
  have hs (x : X) : S x = x - (P x + P x) := rfl
  have inv (x : X) : S (S x) = x := by
    rw [hs,hs,map_sub,map_add,idem]
    abel
  have hd : ∀ t, ∀ d ∈ D, C (T t (P d)) = 0 := by
    intro t d dd
    rcases blind with hl|hr
    · have e := hl 0 d dd
      rw [h.init] at e
      simp [e]
    · exact hr _ _
  have agree (t : ℝ≥0) (d : X) (dd : d ∈ D) : C (S (T t (S d))) = C (T t d) := by
    rcases blind with hl|hr
    · have e := hl 0 d dd
      rw [h.init] at e
      simp only [hs d, e, add_zero, sub_zero, hs, hl t d dd]
    · have hz (x : X) : C (P x) = 0 := by simpa only [h.init] using hr 0 x
      have hc (x : X) : C (S x) = C x := by rw [hs,map_sub,map_add,hz,add_zero,sub_zero]
      rw [hc,hs,map_sub,map_add,map_sub,map_add,hd t d dd,add_zero,sub_zero]
  have comm (t : ℝ≥0) (x : X) : P (T t x) = T t (P x) := by
    have z := intertwine h rig S S inv inv agree t x
    rw [hs, hs, map_sub, map_add] at z
    have u := sub_right_inj.mp z
    have u' : (2:ℝ) • P (T t x) = (2:ℝ) • T t (P x) := by
      rw [two_smul,two_smul,u]
    exact smul_right_injective X (by norm_num : (2:ℝ) ≠ 0) u'
  have unique (a : ℝ≥0 → ℝ) (ha : Continuous a) (az : a 0 = 1)
      (aa : ∀ s t, a (s+t) = a s * a t) (t : ℝ≥0) (x : X) :
      T t (x-P x) + a t • P x = T t x := by
    let V : Evolution X := fun s =>
      (T s).comp (ContinuousLinearMap.id ℝ X - P) + a s • P
    have hv (s : ℝ≥0) (v : X) : V s v = T s (v-P v) + a s • P v := rfl
    have proj (s : ℝ≥0) (v : X) : P (V s v) = a s • P v := by
      rw [hv,map_add,comm,map_sub,idem,sub_self,map_zero,zero_add,map_smul,idem]
    have flow : IsFlow V := by
      constructor
      · intro v
        rw [hv,h.init,az,one_smul,sub_add_cancel]
      · intro s r v
        rw [hv,hv s,proj,hv r,add_sub_cancel_right,h.law,aa,mul_smul]
      · intro v
        exact (h.orbit (v-P v)).add (ha.smul continuous_const)
    have same (s : ℝ≥0) (d : X) (dd : d ∈ D) : C (V s d) = C (T s d) := by
      have hz := hd 0 d dd
      rw [h.init] at hz
      rw [hv,map_add,map_smul,hz,smul_zero,add_zero,map_sub,map_sub,hd s d dd,sub_zero]
    have ve := rig V flow same
    rw [← hv,ve]
  intro x
  have h1 := unique (fun _ => 1) continuous_const rfl (by simp) 1 x
  have h2 := unique (fun s => Real.exp (s : ℝ)) (Real.continuous_exp.comp NNReal.continuous_coe)
    (by simp) (fun s t => by simp only [NNReal.coe_add,Real.exp_add]) 1 x
  have eq := add_left_cancel (h2.trans h1.symm)
  have hz : (Real.exp 1 - 1) • P x = 0 := by
    rw [sub_smul,sub_eq_zero]
    simpa only [NNReal.coe_one] using eq
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)))
#print axioms blind_projection
end Sampling

namespace Sampling
open scoped NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {T : Evolution X} {C : X →L[ℝ] Y} {D : Set X}

theorem hidden_coordinate (h : IsFlow T) (rig : Identified T C D)
    (obs : Observable T C) (f : X →L[ℝ] ℝ) (hd : ∀ d ∈ D, f d = 0)
    (y : X) (hy : C y = 0) (hn : y ≠ 0) : ∀ x, f x = 0 := by
  obtain ⟨a,b,ha,he⟩ : ∃ a b : ℝ, a ≠ 0 ∧ b + a * (1 + b * f y) = 0 := by
    by_cases h0 : f y = 0
    · exact ⟨1,-1,one_ne_zero,by simp [h0]⟩
    · refine ⟨-2 / f y,-2 / f y,div_ne_zero (by norm_num) h0, ?_⟩
      rw [div_mul_cancel₀ _ h0]
      ring
  let S := fun r : ℝ => ContinuousLinearMap.id ℝ X + r • f.smulRight y
  have evalS (r : ℝ) (x : X) : S r x = x + r • (f x • y) := rfl
  have inv (r s : ℝ) (e : s + r * (1 + s * f y) = 0) (x : X) :
      S r (S s x) = x := by
    rw [evalS, evalS, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_smul, smul_smul, add_assoc, ← add_smul]
    rw [show s * f x + r * (f x + s * (f x * f y)) =
          (s + r * (1 + s * f y)) * f x by ring, e, zero_mul, zero_smul, add_zero]
  have hc (x : X) : C (S a x) = C x := by
    rw [evalS, map_add, map_smul, map_smul, hy, smul_zero, smul_zero, add_zero]
  have eq := intertwine h rig (S a) (S b) (inv a b he) (inv b a (by linarith)) (by
    intro t d dd
    rw [hc, evalS, hd d dd, zero_smul, smul_zero, add_zero])
  intro x
  have same : S a x - x = 0 := by
    apply obs
    intro t
    rw [map_sub, ← eq, map_sub, hc, sub_self]
  rw [evalS, add_sub_cancel_left] at same
  exact (smul_eq_zero.mp ((smul_eq_zero.mp same).resolve_left ha)).resolve_right hn
#print axioms hidden_coordinate

/-- Full criterion for a known family of starting states. -/
theorem identification_iff (h : IsFlow T) (C : X →L[ℝ] Y) (D : Set X) :
    Identified T C D ↔ TotalFamily (orbitsOf T D) ∧ Observable T C ∧
      (TotalFamily D ∨ Function.Injective C) := by
  constructor
  · intro rig
    have reach : TotalFamily (orbitsOf T D) := by
      intro f hf x
      by_contra hn
      let y := (f x)⁻¹ • x
      have hy : f y = 1 := by
        unfold y
        rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
      let P := f.smulRight y
      have hp (z : X) : P z = f z • y := rfl
      have hproj (z : X) : P (P z) = P z := by
        rw [hp,hp,map_smul,hy,smul_eq_mul,mul_one]
      have blind (t : ℝ≥0) (d : X) (hd : d ∈ D) : P (T t d) = 0 := by
        rw [hp, hf _ ⟨t,d,hd,rfl⟩,zero_smul]
      have z := blind_projection h rig P hproj (.inl blind) y
      rw [hp,hy,one_smul] at z
      rw [z, map_zero] at hy
      exact zero_ne_one hy
    have obs : Observable T C := by
      intro x hx
      by_contra hn
      obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hn)
      let f : X →L[ℝ] ℝ := ‖x‖⁻¹ • g
      have hf : f x = 1 := by
        change ‖x‖⁻¹ * g x = 1
        rw [hg]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
      let P := f.smulRight x
      have hp (z : X) : P z = f z • x := rfl
      have hproj (z : X) : P (P z) = P z := by
        rw [hp,hp,map_smul,hf,smul_eq_mul,mul_one]
      have blind (t : ℝ≥0) (z : X) : C (T t (P z)) = 0 := by
        rw [hp,map_smul,map_smul,hx,smul_zero]
      have z := blind_projection h rig P hproj (.inr blind) x
      rw [hp,hf,one_smul] at z
      exact hn z
    refine ⟨reach,obs,?_⟩
    by_cases inj : Function.Injective C
    · exact .inr inj
    · have bad : ∃ x y, C x = C y ∧ x ≠ y := by
        by_contra hn
        exact inj (fun x y he => Classical.byContradiction (fun hne => hn ⟨x,y,he,hne⟩))
      obtain ⟨x,y,he,hne⟩ := bad
      exact .inl (fun f hf => hidden_coordinate h rig obs f hf (x-y)
        (by rw [map_sub,he,sub_self]) (sub_ne_zero.mpr hne))
  · rintro ⟨reach,obs,which⟩ U u agree
    rcases which with total|inj
    · have allEq (t : ℝ≥0) (x : X) : C (U t x) = C (T t x) :=
        total_ext total (C.comp (U t)) (C.comp (T t)) (agree t) x
      funext t
      apply ContinuousLinearMap.ext
      intro x
      apply sub_eq_zero.mp
      apply obs
      intro s
      rw [map_sub,map_sub, ← allEq s (U t x), ← u.law, ← h.law, allEq, sub_self]
    · have same (t : ℝ≥0) (d : X) (dd : d ∈ D) : U t d = T t d := inj (agree t d dd)
      funext s
      apply ContinuousLinearMap.ext
      apply total_ext reach
      rintro _ ⟨t,d,dd,rfl⟩
      rw [← same t d dd, ← u.law, same (s+t) d dd, h.law, same t d dd]
#print axioms identification_iff

theorem dense_time_iff (h : IsFlow T) (C : X →L[ℝ] Y) (D : Set X)
    (A : Set ℝ≥0) (denseA : Dense A) :
    (∀ U : Evolution X, IsFlow U →
      (∀ t ∈ A, ∀ d ∈ D, C (U t d) = C (T t d)) → U = T) ↔
    TotalFamily (orbitsOf T D) ∧ Observable T C ∧ (TotalFamily D ∨ Function.Injective C) := by
  rw [← identification_iff h C D]
  constructor
  · exact fun hd U u he => hd U u (fun t _ => he t)
  · intro hi U u he
    apply hi U u
    intro t d dd
    exact congrFun (Continuous.ext_on denseA (C.continuous.comp (u.orbit d))
      (C.continuous.comp (h.orbit d)) (fun s hs => he s hs d dd)) t
#print axioms dense_time_iff
end Sampling

end IdentificationResults


section FourierAndPhase
namespace Sampling
open Finset
open scoped ComplexConjugate

/-- Taking a direct sum of the Fourier blocks preserves the best common
lower bound. Both directions, including arbitrary single-mode tests. -/
theorem frequency_block_iff {I W Y : Type*} [Fintype I]
    [NormedAddCommGroup W] [NormedAddCommGroup Y] (H : I → W → Y)
    (hz : ∀ i, H i 0 = 0) (a : ℝ) :
    (∀ v : I → W, a * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ‖H i (v i)‖ ^ 2) ↔
    (∀ i w, a * ‖w‖ ^ 2 ≤ ‖H i w‖ ^ 2) := by
  classical
  constructor
  · intro h i w
    let v := fun j => if j = i then w else (0:W)
    have he (j : I) : H j (v j) = if j = i then H i w else (0:Y) := by
      by_cases hji : j = i
      · simp [v,hji]
      · simp [v,hji,hz j]
    have hv := h v
    simp_rw [he] at hv
    simpa [v, apply_ite] using hv
  · intro h v
    rw [mul_sum]
    exact sum_le_sum (fun i _ => h i (v i))
#print axioms frequency_block_iff

/-- Two complex vectors have the same rank-one matrix exactly when they
agree up to one unit scalar. The zero target is allowed. -/
theorem complex_phase_lift {J : Type*} (u v : J → ℂ) :
    (∀ i j, u i * conj (u j) = v i * conj (v j)) ↔
    (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, v i = z * u i) := by
  constructor
  · intro h
    have hn (i : J) : ‖u i‖ = ‖v i‖ := by
      have hd := h i i
      rw [Complex.mul_conj,Complex.mul_conj,Complex.ofReal_inj,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hd
      nlinarith [norm_nonneg (u i),norm_nonneg (v i)]
    by_cases hv : ∀ i, v i = 0
    · refine ⟨1,norm_one,fun i => ?_⟩
      have hu : u i = 0 := norm_eq_zero.mp (by rw [hn,hv,norm_zero])
      rw [hu,hv,one_mul]
    obtain ⟨j,hj⟩ := not_forall.mp hv
    have hc : conj (v j) ≠ 0 := norm_ne_zero_iff.mp (by
      rw [Complex.norm_conj]
      exact norm_ne_zero_iff.mpr hj)
    refine ⟨conj (u j) / conj (v j),?_,fun i => ?_⟩
    · rw [norm_div,Complex.norm_conj,Complex.norm_conj,hn,div_self (norm_ne_zero_iff.mpr hj)]
    · rw [mul_comm,← mul_div_assoc,eq_div_iff hc]
      exact (h i j).symm
  · rintro ⟨z,hz,h⟩ i j
    have h1 : z * conj z = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
    rw [h i,h j,map_mul]
    calc
      _ = (z * conj z) * (u i * conj (u j)) := by rw [h1,one_mul]
      _ = _ := by ring
#print axioms complex_phase_lift

/-- The target criterion for complex phaseless measurements, in coordinates.
The two sides compare intensity differences and lifted target differences. -/
theorem intensity_iff {X I J : Type*} (M : X → I → ℂ) (P : X → J → ℂ) :
    (∀ x y, (∀ i, ‖M x i‖ ^ 2 - ‖M y i‖ ^ 2 = 0) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j, P y j = z * P x j) ↔
    (∀ x y, (∀ i, ‖M x i‖ ^ 2 - ‖M y i‖ ^ 2 = 0) →
      ∀ j k, P x j * conj (P x k) - P y j * conj (P y k) = 0) := by
  constructor
  · intro h x y he j k
    exact sub_eq_zero.mpr ((complex_phase_lift (P x) (P y)).mpr (h x y he) j k)
  · intro h x y he
    exact (complex_phase_lift (P x) (P y)).mp (fun j k => sub_eq_zero.mp (h x y he j k))
#print axioms intensity_iff
end Sampling
end FourierAndPhase
end ProofsDynamicalSampling

/-! ## Window -/
section ProofsWindow
/-! Window transfer for arbitrary sensor families.
We use the net of finite sums, so no global pointwise Bessel bound and no
assumed L2 analysis or representation theorem is used. -/
open Set MeasureTheory Finset
namespace Sampling
noncomputable section
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Operator (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X

def recordEnergy (U : ℝ → Operator X) (C : I → X →L[ℝ] Y)
    (F : Finset I) (b : ℝ) (x : X) : ℝ :=
  ∑ i ∈ F, ∫ t in (0:ℝ)..b, ‖C i (U t x)‖^2

/-- Uniform upper inequality and a lower inequality witnessed by a finite
partial sum. The witnessing set may depend on x. -/
def FrameAt (U : ℝ → Operator X) (C : I → X →L[ℝ] Y) (b : ℝ) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    (∀ F x, recordEnergy U C F b x ≤ B * ‖x‖^2) ∧
    ∀ x, ∃ F, a * ‖x‖^2 ≤ recordEnergy U C F b x

theorem family_transfer {Z : Type*} (U : ℝ → Operator X) (Q : Z → ℝ → X → ℝ)
    (an : AnalyticOnNhd ℝ U (Ioi 0))
    (pos : ∀ F t x, 0 ≤ t → 0 ≤ Q F t x)
    (zero : ∀ F x, Q F 0 x = 0)
    (join : ∀ F x s b, 0 ≤ s → 0 ≤ b → Q F (s+b) x = Q F s x + Q F b (U s x))
    (add : ∀ F b x y, 0 ≤ b → Q F b (x+y) ≤ 2 * (Q F b x + Q F b y))
    (sq : ∀ F b (r : ℝ) x, 0 ≤ b → Q F b (r • x) = ‖r‖^2 * Q F b x)
    {a B T : ℝ} (ha : 0 < a) (hB : 0 < B) (hT : 0 < T)
    (up : ∀ F x, Q F T x ≤ B * ‖x‖^2)
    (lo : ∀ x, ∃ F, a * ‖x‖^2 ≤ Q F T x) (L : ℝ) (hl : 0 < L) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ (∀ F x, Q F L x ≤ M * ‖x‖^2) ∧
      ∀ x, ∃ F, d * ‖x‖^2 ≤ Q F L x := by
  have mono (F : Z) (x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      Q F s x ≤ Q F t x := by
    have h := join F x s (t-s) hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h
    rw [h]
    exact le_add_of_nonneg_right (pos _ _ _ (sub_nonneg.mpr hst))
  have bound (V : Operator X) (x : X) : B * ‖V x‖^2 ≤ B * ‖V‖^2 * ‖x‖^2 := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm x) 2) hB.le
  have upper (n : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ F x, Q F (n*T) x ≤ M * ‖x‖^2 := by
    induction n with
    | zero =>
      refine ⟨1,one_pos,fun F x => ?_⟩
      simp [zero]
    | succ n ih =>
      obtain ⟨M,hm,h⟩ := ih
      refine ⟨M+B*‖U (n*T)‖^2,by positivity,fun F x => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,join F x _ _ (by positivity) hT.le,add_mul]
      exact add_le_add (h F x) ((up F _).trans (bound _ _))
  obtain ⟨m,hm⟩ := exists_nat_gt (L/T)
  obtain ⟨M,hM,hup⟩ := upper m
  let b := min T (L/2)
  have hb : 0 < b := lt_min hT (half_pos hl)
  have small : b ≤ T := min_le_left _ _
  have half : b ≤ L/2 := min_le_right _ _
  let D : Submodule ℝ (Operator X) := {
    carrier := {V | ∃ K : ℝ, 0 ≤ K ∧ ∀ F x, Q F b (V x) ≤ K * Q F L x}
    zero_mem' := by
      refine ⟨0,le_rfl,fun F x => ?_⟩
      have z := sq F b 0 x hb.le
      simpa using z.le
    add_mem' := by
      rintro V W ⟨c,hc,p⟩ ⟨d,hd,q⟩
      refine ⟨2*(c+d),by positivity, fun F x => ?_⟩
      rw [ContinuousLinearMap.add_apply,mul_assoc,add_mul]
      exact (add F b _ _ hb.le).trans
        (mul_le_mul_of_nonneg_left (add_le_add (p F x) (q F x)) (by norm_num))
    smul_mem' := by
      rintro r V ⟨c,hc,p⟩
      refine ⟨‖r‖^2*c, by positivity, fun F x => ?_⟩
      rw [ContinuousLinearMap.smul_apply,sq F b _ _ hb.le,mul_assoc]
      exact mul_le_mul_of_nonneg_left (p F x) (sq_nonneg _)
    }
  have early (s : ℝ) (hs : 0 ≤ s) (hlt : s < b) : U s ∈ D := by
    refine ⟨1, zero_le_one, fun F x => ?_⟩
    have h := mono F x (add_nonneg hs hb.le) (show s+b ≤ L by linarith)
    rw [join F x s b hs hb.le] at h
    rw [one_mul]
    exact (le_add_of_nonneg_left (pos F s x hs)).trans h
  have mem (s : ℝ) (hs : 0 ≤ s) : U s ∈ closure (D : Set (Operator X)) := by
    rcases hs.eq_or_lt with e|e
    · exact subset_closure (early _ hs (e ▸ hb))
    exact analytic_mem_closed D.topologicalClosure D.isClosed_topologicalClosure U an hb
      (fun t ht => D.le_topologicalClosure (early t ht.1.le ht.2)) s e
  have localCost (s : ℝ) (hs : 0 ≤ s) (ε : ℝ) (he : 0 < ε) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ F x, Q F b (U s x) ≤ ε * ‖x‖^2 + K * Q F L x := by
    obtain ⟨V,hv,dist⟩ := Metric.mem_closure_iff.mp (mem s hs)
      (Real.sqrt (ε / (2*B))) (by positivity)
    obtain ⟨k,hk,hv⟩ := hv
    rw [dist_eq_norm] at dist
    have hvn := pow_le_pow_left₀ (norm_nonneg _) dist.le 2
    rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at hvn
    refine ⟨2*k, by positivity, fun F x => ?_⟩
    have hd := (mono F ((U s - V) x) hb.le small).trans
      ((up F _).trans (bound (U s - V) x))
    have hvb := add F b ((U s - V) x) (V x) hb.le
    rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at hvb
    rw [ContinuousLinearMap.sub_apply] at hd
    linarith [hv F x, mul_le_mul_of_nonneg_right hvn (sq_nonneg ‖x‖)]
  have cost (n : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ K : ℝ, 0 < K ∧ ∀ F x, Q F (n*b) x ≤ ε * ‖x‖^2 + K * Q F L x := by
    induction n generalizing ε with
    | zero =>
      refine ⟨1, one_pos, fun F x => ?_⟩
      rw [Nat.cast_zero,zero_mul,zero,one_mul]
      exact add_nonneg (by positivity) (pos F _ _ hl.le)
    | succ n ih =>
      obtain ⟨k,hk,h⟩ := ih (ε/2) (half_pos he)
      obtain ⟨r,hr,p⟩ := localCost (n*b) (by positivity) (ε/2) (half_pos he)
      refine ⟨k+r,by positivity,fun F x => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,join _ _ _ _ (by positivity) hb.le]
      linarith [h F x, p F x]
  obtain ⟨n,hn⟩ := exists_nat_gt (T/b)
  obtain ⟨K,hk,c⟩ := cost n (a/2) (half_pos ha)
  refine ⟨a/(2*K),M,by positivity,hM, fun F x =>
    (mono F x hl.le ((div_lt_iff₀ hT).mp hm).le).trans (hup F x),fun x => ?_⟩
  obtain ⟨F,hf⟩ := lo x
  refine ⟨F,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [c F x,mono F x hT.le ((div_lt_iff₀ hb).mp hn).le]
#print axioms family_transfer
end
end Sampling


namespace Sampling
open MeasureTheory Set Finset
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Window transfer directly from the measured integrals of any sensor family.
No uniform pointwise Bessel estimate is among the hypotheses. -/
theorem sensor_window (U : ℝ → Operator X) (C : I → X →L[ℝ] Y)
    (sem : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, U (s+t) x = U t (U s x))
    (an : AnalyticOnNhd ℝ U (Ioi 0))
    (hi : ∀ i x a b, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => ‖C i (U t x)‖^2) volume a b)
    {T : ℝ} (ht : 0 < T) (frame : FrameAt U C T) (L : ℝ) (hl : 0 < L) :
    FrameAt U C L := by
  obtain ⟨a,B,ha,hB,up,lo⟩ := frame
  apply family_transfer U (recordEnergy U C) an _ _ _ _ _ ha hB ht up lo L hl
  · intro F t x ht'
    exact sum_nonneg fun _ _ => intervalIntegral.integral_nonneg ht' (fun _ _ => sq_nonneg _)
  · intro F x
    simp [recordEnergy]
  · intro F x s b hs hb
    unfold recordEnergy
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he : (∫ t in (0:ℝ)..b, ‖C i (U t (U s x))‖^2) =
        ∫ t in (0:ℝ)..b, ‖C i (U (s+t) x)‖^2 := by
      apply intervalIntegral.integral_congr
      intro t h
      rw [uIcc_of_le hb] at h
      simp only [sem s hs t h.1 x]
    rw [he,intervalIntegral.integral_comp_add_left (fun t => ‖C i (U t x)‖^2) s,add_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals (hi i x 0 s le_rfl hs)
      (hi i x s (s+b) hs (by linarith))).symm
  · intro F b x y hb
    unfold recordEnergy
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    have hx := hi i x 0 b le_rfl hb
    have hy := hi i y 0 b le_rfl hb
    rw [← intervalIntegral.integral_add hx hy,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hb (hi i (x+y) _ _ le_rfl hb)
      ((hx.add hy).const_mul 2)
    intro t _
    simp only [map_add]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (C i (U t x)) (C i (U t y))) 2
    nlinarith [sq_nonneg (‖C i (U t x)‖ - ‖C i (U t y)‖)]
  · intro F b r x _
    unfold recordEnergy
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_smul,norm_smul,mul_pow,intervalIntegral.integral_const_mul]

/-- Strong continuity on the half-line is enough for every sensor integral. -/
theorem strong_sensor_window (U : ℝ → Operator X) (C : I → X →L[ℝ] Y)
    (sem : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, U (s+t) x = U t (U s x))
    (an : AnalyticOnNhd ℝ U (Ioi 0))
    (ct : ∀ x, ContinuousOn (fun t => U t x) (Ici 0))
    {T : ℝ} (ht : 0 < T) (frame : FrameAt U C T) (L : ℝ) (hl : 0 < L) :
    FrameAt U C L := by
  apply sensor_window U C sem an _ ht frame L hl
  intro i x a b ha hb
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  exact (((C i).continuous.comp_continuousOn (ct x)).norm.pow 2).mono
    (fun t h => le_trans ha h.1)
#print axioms sensor_window
#print axioms strong_sensor_window
end Sampling
end ProofsWindow

/-! ## Frames -/
section ProofsFrames
/-! Tests using only finite samples and finite-dimensional trial data. -/
namespace Sampling
open Set Finset Filter Topology
noncomputable section
variable {I X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

def SumFrame (q : I → X → ℝ) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ x, Summable (fun i => q i x) ∧
    a * ‖x‖^2 ≤ ∑' i, q i x ∧ (∑' i, q i x) ≤ B * ‖x‖^2

theorem sum_frame_iff (q : I → X → ℝ) (pos : ∀ i x, 0 ≤ q i x) :
    SumFrame q ↔ ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      (∀ (F : Finset I) x, ∑ i ∈ F, q i x ≤ B * ‖x‖^2) ∧
      ∀ x, ∃ F : Finset I, a * ‖x‖^2 ≤ ∑ i ∈ F, q i x := by
  constructor
  · rintro ⟨a,B,ha,hB,h⟩
    refine ⟨a/2,B,half_pos ha,hB,fun F x =>
      ((h x).1.sum_le_tsum F (fun i _ => pos i x)).trans (h x).2.2, fun x => ?_⟩
    by_cases hx : x = 0
    · exact ⟨∅,by simp [hx]⟩
    have lt : a / 2 * ‖x‖^2 < ∑' i, q i x :=
      (mul_lt_mul_of_pos_right (half_lt_self ha) (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le
        (h x).2.1
    obtain ⟨F,hf⟩ := ((h x).1.hasSum.eventually (lt_mem_nhds lt)).exists
    exact ⟨F,hf.le⟩
  · rintro ⟨a,B,ha,hB,up,lo⟩
    refine ⟨a,B,ha,hB,fun x => ?_⟩
    have sm : Summable (fun i => q i x) :=
      summable_of_sum_le (fun i => pos i x) (fun F => up F x)
    obtain ⟨F,hf⟩ := lo x
    exact ⟨sm,hf.trans (sm.sum_le_tsum F (fun i _ => pos i x)),
      le_of_tendsto sm.hasSum (Eventually.of_forall fun G => up G x)⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]
def cut (C : I → X →L[ℝ] Y) (F : Finset I) (x : X) := ∑ i ∈ F, ‖C i x‖^2

theorem cut_continuous (C : I → X →L[ℝ] Y) (F : Finset I) : Continuous (cut C F) :=
  continuous_finset_sum _ (fun i _ => (C i).continuous.norm.pow 2)

/-- A dense set may be used, with the finite lower witness depending on the test. -/
theorem dense_cut_iff (C : I → X →L[ℝ] Y) (D : Set X) (hd : Dense D) :
    SumFrame (fun i x => ‖C i x‖^2) ↔
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    (∀ F, ∀ x ∈ D, cut C F x ≤ B * ‖x‖^2) ∧
    ∀ x ∈ D, ∃ F, a * ‖x‖^2 ≤ cut C F x := by
  rw [sum_frame_iff _ (fun _ _ => sq_nonneg _)]
  constructor
  · rintro ⟨a,B,ha,hB,up,lo⟩
    exact ⟨a,B,ha,hB,fun F x _ => up F x,fun x _ => lo x⟩
  rintro ⟨a,B,ha,hB,up,lo⟩
  have full (F : Finset I) (x : X) : cut C F x ≤ B * ‖x‖^2 := by
    have cl := isClosed_le (cut_continuous C F) (continuous_const.mul (continuous_norm.pow 2) :
      Continuous (fun y : X => B * ‖y‖^2))
    exact closure_minimal (fun y hy => up F y hy) cl (hd x)
  refine ⟨a/4,B,by positivity,hB,full,fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨∅,by simp [hx]⟩
  by_contra! bad
  have atD (y : X) (hy : y ∈ D) :
      a * ‖y‖^2 ≤ 2*(a/4 * ‖x‖^2 + B * ‖y-x‖^2) := by
    obtain ⟨F,hf⟩ := lo y hy
    have cmp : cut C F y ≤ 2*(cut C F x + cut C F (y-x)) := by
      unfold cut
      rw [← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro i _
      have sub : ‖C i y‖ ≤ ‖C i x‖ + ‖C i (y-x)‖ := by
        simpa only [map_sub,add_sub_cancel] using norm_add_le (C i x) (C i y - C i x)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) sub 2,
        sq_nonneg (‖C i x‖ - ‖C i (y-x)‖)]
    exact (hf.trans cmp).trans (mul_le_mul_of_nonneg_left
      (add_le_add (bad F).le (full F _)) (by norm_num))
  have all : a * ‖x‖^2 ≤ 2*(a/4 * ‖x‖^2 + B * ‖x-x‖^2) := by
    have cl : IsClosed {y : X | a * ‖y‖^2 ≤ 2*(a/4 * ‖x‖^2 + B * ‖y-x‖^2)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun y hy => atD y hy) cl (hd x)
  rw [sub_self, norm_zero] at all
  nlinarith [mul_pos ha (pow_pos (norm_pos_iff.mpr hx) 2)]
#print axioms cut_continuous
#print axioms sum_frame_iff
#print axioms dense_cut_iff
end
end Sampling


namespace Sampling
open Set Finset MeasureTheory
variable {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compact_cut_iff (C : I → X →L[ℝ] Y) (D : Set X) (hd : Dense D) :
    SumFrame (fun i x => ‖C i x‖^2) ↔
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    (∀ F, ∀ x ∈ D, cut C F x ≤ B * ‖x‖^2) ∧
    ∀ K : Set X, IsCompact K → K ⊆ D → (0:X) ∉ K →
      ∃ F, ∀ x ∈ K, a * ‖x‖^2 ≤ cut C F x := by
  classical
  rw [dense_cut_iff C D hd]
  constructor
  · rintro ⟨a,B,ha,hB,up,lo⟩
    refine ⟨a/2,B,half_pos ha,hB,up,fun K hk kd kn => ?_⟩
    let U := fun F : Finset I => {x : X | a/2 * ‖x‖^2 < cut C F x}
    have op (F : Finset I) : IsOpen (U F) :=
      isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) (cut_continuous C F)
    have cv : K ⊆ ⋃ F, U F := by
      intro x hx
      obtain ⟨F,hf⟩ := lo x (kd hx)
      have ne : x ≠ 0 := by rintro rfl; exact kn hx
      exact mem_iUnion.mpr ⟨F,(mul_lt_mul_of_pos_right (half_lt_self ha)
        (pow_pos (norm_pos_iff.mpr ne) 2)).trans_le hf⟩
    obtain ⟨L,hL⟩ := hk.elim_finite_subcover U op cv
    refine ⟨L.biUnion id, fun x hx => ?_⟩
    obtain ⟨F,hf⟩ := mem_iUnion.mp (hL hx)
    obtain ⟨hF,hxF⟩ := mem_iUnion.mp hf
    change a / 2 * ‖x‖^2 < cut C F x at hxF
    apply hxF.le.trans
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_biUnion.mpr ⟨F,hF,hi⟩)
      (fun _ _ _ => sq_nonneg _)
  · rintro ⟨a,B,ha,hB,up,lo⟩
    refine ⟨a,B,ha,hB,up,fun x hx => ?_⟩
    by_cases hz : x = 0
    · exact ⟨∅,by simp [hz,cut]⟩
    obtain ⟨F,hF⟩ := lo {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx)
      (by simpa using Ne.symm hz)
    exact ⟨F,hF x rfl⟩
#print axioms compact_cut_iff

/-- No separability or common instantaneous upper bound. -/
theorem sum_sensor_window (U : ℝ → Operator X) (C : I → X →L[ℝ] Y)
    (sem : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, U (s+t) x = U t (U s x))
    (an : AnalyticOnNhd ℝ U (Ioi 0))
    (hi : ∀ i x a b, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => ‖C i (U t x)‖^2) volume a b)
    {T : ℝ} (ht : 0 < T)
    (frame : SumFrame (fun i x => ∫ t in (0:ℝ)..T, ‖C i (U t x)‖^2))
    (L : ℝ) (hl : 0 < L) : SumFrame (fun i x => ∫ t in (0:ℝ)..L, ‖C i (U t x)‖^2) := by
  have eq (s : ℝ) (hs : 0 < s) :
      SumFrame (fun i x => ∫ t in (0:ℝ)..s, ‖C i (U t x)‖^2) ↔ FrameAt U C s :=
    sum_frame_iff _ (fun i x => intervalIntegral.integral_nonneg hs.le (fun _ _ => sq_nonneg _))
  exact (eq L hl).mpr (sensor_window U C sem an hi ht ((eq T ht).mp frame) L hl)
#print axioms sum_sensor_window
end Sampling
end ProofsFrames

/-! ## Span -/
section ProofsSpan
namespace Sampling
open Set
open scoped InnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite quadratic test for density, with no assumption on upper
or lower frame bounds, and without inverting singular Gram matrices. -/
theorem completeness_iff (e : J → H) (unit : ∀ j, ‖e j‖ = 1)
    (total : Dense (Submodule.span ℂ (range e) : Set H)) (v : I → H) :
    Dense (Submodule.span ℂ (range v) : Set H) ↔
    ∀ j, ∀ ε : ℝ, 0 < ε → ∃ c : I →₀ ℂ,
      let w := c.sum fun i a => a • v i
      1 + ‖w‖^2 < 2*(⟪e j, w⟫_ℂ).re + ε^2 := by
  let S := Submodule.span ℂ (range v)
  have eq (j : J) (ε : ℝ) (he : 0 < ε) (w : H) :
      dist (e j) w < ε ↔ 1 + ‖w‖^2 < 2*(⟪e j,w⟫_ℂ).re + ε^2 := by
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) he.le, @norm_sub_sq ℂ _ _ _ _ _ _, unit j]
    change (1:ℝ)^2 - 2*(⟪e j,w⟫_ℂ).re + ‖w‖^2 < ε^2 ↔ _
    constructor <;> intro h <;> linarith
  constructor
  · intro hv j ε he
    obtain ⟨w,hw,lt⟩ := Metric.mem_closure_iff.mp (hv (e j)) ε he
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    exact ⟨c,by simpa only [hc] using (eq j ε he w).mp lt⟩
  intro test
  have contain : Submodule.span ℂ (range e) ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨c,hc⟩ := test j ε he
    exact ⟨_,Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c,rfl⟩,(eq j ε he _).mpr hc⟩
  intro x
  exact closure_minimal contain S.isClosed_topologicalClosure (total x)
#print axioms completeness_iff
end Sampling
end ProofsSpan

/-! ## Spectral -/
section ProofsSpectral
/-! The positive-time analytic step for a bounded spectral calculus.
Only the algebra of bounded multipliers on the nonzero spectral part
is relevant. The logarithm is not required to be bounded below. -/
namespace Sampling
open Set Filter Topology MeasureTheory
noncomputable section
variable {S E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

structure PowerModel (ev : S → E →ₐ[ℂ] ℂ) (l : S → ℂ) (U : ℂ → E) (M : ℝ) : Prop where
  ct : ∀ i, Continuous (ev i)
  norming : ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ i, ‖ev i x‖ ≤ r) → ‖x‖ ≤ r
  pos : 0 ≤ M
  above : ∀ i, (l i).re ≤ M
  arg : ∀ i, |(l i).im| ≤ M
  trunc : ∀ n : ℕ, ∃ a : E, ∀ i, ev i a = if -(n:ℝ) ≤ (l i).re then l i else -(n:ℂ)
  law : ∀ z : ℂ, 0 < z.re → ∀ i, ev i (U z) = Complex.exp (z*l i)

variable {ev : S → E →ₐ[ℂ] ℂ} {l : S → ℂ} {U : ℂ → E} {M : ℝ}

theorem PowerModel.holomorphic [NormedAlgebra ℚ E] (h : PowerModel ev l U M) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℂ U (t : ℂ) := by
  choose a ha using h.trunc
  let V := fun (n : ℕ) (z : ℂ) => NormedSpace.exp (z • a n)
  let D := {z : ℂ | t/2 < z.re ∧ |z.im| < 1}
  have op : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have mem : (t:ℂ) ∈ D := by
    change t/2 < (t:ℂ).re ∧ |(t:ℂ).im| < 1
    simp [half_lt_self ht]
  have unif : TendstoUniformlyOn V U atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt ((M - Real.log (ε/3))/(t/2))
    apply eventually_atTop.2
    refine ⟨N,fun n hn z hz => ?_⟩
    have rel := (div_lt_iff₀ (half_pos ht)).mp
      (hN.trans_le (Nat.cast_le.mpr hn : (N:ℝ) ≤ (n:ℝ)))
    have ht' : 0 < z.re := (half_pos ht).trans hz.1
    have hm := h.pos
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (h.norming _ (2*(ε/3)) (by positivity) _) (by linarith)
    intro i
    have hv : ev i (V n z) = Complex.exp (z * ev i (a n)) := by
      unfold V
      rw [NormedSpace.map_exp (ev i) (h.ct i),map_smul,smul_eq_mul,Complex.exp_eq_exp_ℂ]
    rw [map_sub,h.law z ht',hv,ha]
    split
    · simp; positivity
    next hx =>
      have small (b : ℂ) (hb : b.re ≤ -(n:ℝ)) (hi : |b.im| ≤ M) :
          ‖Complex.exp (z*b)‖ ≤ ε/3 := by
        rw [Complex.norm_exp,Complex.mul_re,← Real.exp_log (show 0 < ε/3 by positivity),
          Real.exp_le_exp]
        have h₁ : |z.im*b.im| ≤ M := by
          rw [abs_mul]
          simpa using mul_le_mul hz.2.le hi (abs_nonneg _) zero_le_one
        have h₂ := mul_le_mul_of_nonneg_left hb ht'.le
        have h₃ := mul_le_mul_of_nonneg_right hz.1.le (Nat.cast_nonneg (α := ℝ) n)
        linarith [(abs_le.mp h₁).1]
      exact (norm_sub_le _ _).trans ((add_le_add (small (l i) (le_of_not_ge hx) (h.arg i))
        (small (-(n:ℂ)) (by simp) (by simpa using hm))).trans (by linarith))
  have diff (n : ℕ) : DifferentiableOn ℂ (V n) D := by
    intro z _
    have f : AnalyticAt ℂ (fun w : ℂ => w • a n) z :=
      analyticAt_id.smul analyticAt_const
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) (z • a n)).comp (f := fun w : ℂ => w • a n) f).differentiableAt.differentiableWithinAt
  exact (unif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall diff) op).analyticOnNhd op _ mem
#print axioms PowerModel.holomorphic
end
end Sampling

namespace Sampling
open Set Filter Topology MeasureTheory
noncomputable section
variable {S E I X Y : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ev : S → E →ₐ[ℂ] ℂ} {l : S → ℂ} {U : ℂ → E} {M : ℝ}

/-- The representation may discard a zero spectral summand. No continuity
at time zero, global Bessel bound or log inverse is assumed. -/
theorem spectral_window [NormedAlgebra ℚ E] (h : PowerModel ev l U M) (R : E →L[ℝ] Operator X)
    (mult : ∀ a b x, R (a*b) x = R b (R a x))
    (W : ℝ → Operator X) (start : ∀ x, W 0 x = x)
    (rep : ∀ t : ℝ, 0 < t → W t = R (U (t:ℂ))) (C : I → X →L[ℝ] Y)
    {T : ℝ} (ht : 0 < T)
    (frame : SumFrame (fun i x => ∫ t in (0:ℝ)..T, ‖C i (W t x)‖^2))
    (L : ℝ) (hl : 0 < L) : SumFrame (fun i x => ∫ t in (0:ℝ)..L, ‖C i (W t x)‖^2) := by
  have sem (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht' : 0 ≤ t) (x : X) :
      W (s+t) x = W t (W s x) := by
    rcases hs.eq_or_lt with hs|hs
    · subst s
      rw [zero_add,start]
    rcases ht'.eq_or_lt with he|he
    · subst t
      rw [add_zero,start]
    have hp : U ((s+t:ℝ):ℂ) = U (s:ℂ) * U (t:ℂ) := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      apply h.norming _ _ le_rfl
      intro i
      rw [map_sub,map_mul,h.law _ (by simpa using add_pos hs he),
        h.law _ (by simpa using hs), h.law _ (by simpa using he),
        Complex.ofReal_add,add_mul,Complex.exp_add,sub_self,norm_zero]
    rw [rep s hs,rep t he,rep _ (add_pos hs he),hp,mult]
  have an : AnalyticOnNhd ℝ W (Ioi 0) := by
    intro t ht'
    have ha : AnalyticAt ℝ U (t:ℂ) := h.holomorphic ht' |>.restrictScalars
    have hb : AnalyticAt ℝ (fun r : ℝ => R (U (r:ℂ))) t :=
      (R.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt t))
    exact hb.congr ((eventually_gt_nhds ht').mono fun r hr => (rep r hr).symm)
  apply sum_sensor_window W C sem an _ ht frame L hl
  intro i x a b ha hab
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have ct : ContinuousOn (fun t => ‖C i (W t x)‖^2) (Ioc a b) := by
    intro t ht'
    have ct := (an t (ha.trans_lt ht'.1)).continuousAt
    exact (((C i).continuous.continuousAt.comp (ct.clm_apply continuousAt_const)).norm.pow 2).continuousWithinAt
  let K := (‖C i‖ * ((‖R‖ * Real.exp (b*M))*‖x‖))^2
  have major : IntegrableOn (fun _ => K) (Ioc a b) volume := integrableOn_const
    (measure_Ioc_lt_top.ne)
  apply Integrable.mono' major (ct.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
  have tp : 0 < t := ha.trans_lt ht'.1
  have bd : ‖U (t:ℂ)‖ ≤ Real.exp (b*M) := by
    apply h.norming _ _ (Real.exp_pos _).le
    intro j
    rw [h.law _ (by simpa using tp),Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left (h.above j) tp.le).trans
      (mul_le_mul_of_nonneg_right ht'.2 h.pos)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),rep t tp]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((C i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((R (U (t:ℂ))).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _)))
      (norm_nonneg _))) (norm_nonneg _))
#print axioms spectral_window
end
end Sampling
end ProofsSpectral

/-! ## Shift -/
section ProofsShift
namespace Sampling.Transport
open MeasureTheory Set Filter
noncomputable section
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def obsSet : Set ℝ := (Ioo (0:ℝ) 2)ᶜ
lemma obsMeas : MeasurableSet obsSet := measurableSet_Ioo.compl

def mask (x : H) : H := ((Lp.memLp x).indicator obsMeas).toLp _
lemma masked (x : H) : (mask x : ℝ → ℂ) =ᵐ[volume] obsSet.indicator (x : ℝ → ℂ) :=
  (MemLp.coeFn_toLp _)

lemma contract (x : H) : ‖mask x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [masked x] with u hu
  rw [hu]
  by_cases h : u ∈ obsSet <;> simp [h]

def sensor : H →L[ℂ] H := LinearMap.mkContinuous
  ({ toFun := mask
     map_add' := by
       intro x y
       apply Lp.ext
       filter_upwards [masked (x+y),masked x,masked y,Lp.coeFn_add x y,
         Lp.coeFn_add (mask x) (mask y)] with u h1 h2 h3 h4 h5
       rw [h1,h5,Pi.add_apply,h2,h3]
       by_cases h : u ∈ obsSet
       · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,h4]
         rfl
       · simp [h]
     map_smul' := by
       intro c x
       change mask (c • x) = c • mask x
       apply Lp.ext
       filter_upwards [masked (c • x),masked x,Lp.coeFn_smul c x,
         Lp.coeFn_smul c (mask x)] with u h1 h2 h3 h4
       rw [h1,h4,Pi.smul_apply,h2]
       by_cases h : u ∈ obsSet <;> simp [h,h3]
    } : H →ₗ[ℂ] H) 1 (fun x => by rw [one_mul]; exact contract x)

def tau (t : ℝ) : C(ℝ,ℝ) := ⟨fun u => u+t,continuous_id.add continuous_const⟩
lemma mp (t : ℝ) : MeasurePreserving (tau t) volume volume :=
  measurePreserving_add_right volume t

def shift (t : ℝ) : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (tau t) (mp t)).toContinuousLinearMap
lemma trans (t : ℝ) (x : H) : (shift t x : ℝ → ℂ) =ᵐ[volume] fun u => x (u+t) :=
  Lp.coeFn_compMeasurePreserving x (mp t)
lemma isometry (t : ℝ) (x : H) : ‖shift t x‖ = ‖x‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (tau t) (mp t)).norm_map x

theorem group_law (s t : ℝ) (x : H) : shift (s+t) x = shift s (shift t x) := by
  apply Lp.ext
  filter_upwards [trans (s+t) x,trans s (shift t x),
    (mp s).quasiMeasurePreserving.ae (trans t x)] with u h1 h2 h3
  change (shift t x) (u+s) = x (u+s+t) at h3
  rw [h1,h2,h3,add_assoc]

theorem strong (x : H) : Continuous (fun t => shift t x) := by
  have ht : Continuous tau := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  exact (show Continuous (fun _ : ℝ => x) from continuous_const).compMeasurePreservingLp
    ht mp (by norm_num)

theorem cover (x : H) : ‖x‖^2 ≤ 2 * (‖sensor x‖^2 + ‖sensor (shift 2 x)‖^2) := by
  have h : ‖shift 2 (x - mask x)‖ ≤ ‖mask (shift 2 x)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [trans 2 (x-mask x),masked (shift 2 x),trans 2 x,
      (mp 2).quasiMeasurePreserving.ae (masked x),
      (mp 2).quasiMeasurePreserving.ae (Lp.coeFn_sub x (mask x))] with u h1 h2 h3 h4 h5
    change mask x (u+2) = obsSet.indicator (x : ℝ → ℂ) (u+2) at h4
    change (x-mask x) (u+2) = x (u+2) - mask x (u+2) at h5
    rw [h1,h5,h4,h2]
    by_cases h : u+2 ∈ obsSet
    · simp [h]
    · have outside : u ∈ obsSet := by
        simp only [obsSet,mem_compl_iff,mem_Ioo,not_not] at h ⊢
        intro he
        linarith [he.1,h.2]
      simp [h,outside,h3]
  rw [isometry] at h
  have b := (norm_sub_norm_le x (mask x)).trans h
  change ‖x‖^2 ≤ 2 * (‖mask x‖^2 + ‖mask (shift 2 x)‖^2)
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) (sub_le_iff_le_add.mp b) 2,
    sq_nonneg (‖mask x‖-‖mask (shift 2 x)‖)]
#print axioms obsMeas
#print axioms masked
#print axioms contract
#print axioms mp
#print axioms trans
#print axioms isometry
#print axioms group_law
#print axioms strong
#print axioms cover
end
end Sampling.Transport


namespace Sampling.Transport
open MeasureTheory Set Filter
noncomputable section
theorem long_record (x : H) :
    ‖x‖^2 ≤ (∫ t in (0:ℝ)..4, ‖sensor (shift t x)‖^2) ∧
    (∫ t in (0:ℝ)..4, ‖sensor (shift t x)‖^2) ≤ 4*‖x‖^2 := by
  let f : ℝ → ℝ := fun t => ‖sensor (shift t x)‖^2
  have ct : Continuous f := (sensor.continuous.comp (strong x)).norm.pow 2
  have ci (a b : ℝ) := ct.intervalIntegrable a b (μ := volume)
  constructor
  · have ci' : IntervalIntegrable (fun t => f (t+2)) volume 0 2 :=
      (show Continuous (fun t => f (t+2)) from ct.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    have low : (∫ _t in (0:ℝ)..2, ‖x‖^2) ≤ ∫ t in (0:ℝ)..2, 2*(f t + f (t+2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (((ci 0 2).add ci').const_mul 2)
      intro t _
      have h := cover (shift t x)
      rw [isometry,← group_law,add_comm 2 t] at h
      exact h
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ci 0 2)
        ci',
      intervalIntegral.integral_comp_add_right f 2,zero_add,show (2:ℝ)+2=4 by norm_num,
      intervalIntegral.integral_add_adjacent_intervals (ci 0 2) (ci 2 4)] at low
    change ‖x‖^2 ≤ ∫ t in (0:ℝ)..4, f t
    linarith
  · have up : (∫ t in (0:ℝ)..4, f t) ≤ ∫ _t in (0:ℝ)..4, ‖x‖^2 := by
      apply intervalIntegral.integral_mono_on (by norm_num) (ci _ _) intervalIntegrable_const
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _) ((contract _).trans (isometry t x).le) 2
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at up
    exact up

theorem short_record : ∃ x : H, ‖x‖ = 1 ∧ (∫ t in (0:ℝ)..1, ‖sensor (shift t x)‖^2) = 0 := by
  have hm : MeasurableSet (Ioo (1:ℝ) 2) := measurableSet_Ioo
  have hf : volume (Ioo (1:ℝ) 2) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let x : H := indicatorConstLp 2 hm hf (1:ℂ)
  refine ⟨x,?_,?_⟩
  · unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.volume_real_Ioo]
    norm_num
  have off (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : sensor (shift t x) = 0 := by
    change mask (shift t x) = 0
    apply Lp.ext
    have hx : (x : ℝ → ℂ) =ᵐ[volume] (Ioo (1:ℝ) 2).indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [masked (shift t x),trans t x,(mp t).quasiMeasurePreserving.ae hx,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu hv hw hz
    change x (u+t) = (Ioo (1:ℝ) 2).indicator (fun _ => (1:ℂ)) (u+t) at hw
    rw [hu,hz]
    by_cases h : u ∈ obsSet
    · have p : u+t ∉ Ioo (1:ℝ) 2 := by
        intro hp
        exact h (show u ∈ Ioo (0:ℝ) 2 from ⟨by linarith [ht.2,hp.1],by linarith [ht.1,hp.2]⟩)
      rw [indicator_of_mem h,hv,hw,indicator_of_notMem p]
      rfl
    · simp [h]
  have same : (∫ t in (0:ℝ)..1, ‖sensor (shift t x)‖^2) = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [off t ht]
  simpa using same

theorem translation_counterexample :
    (∀ x, shift 0 x = x) ∧ (∀ s t x, shift (s+t) x = shift s (shift t x)) ∧
    (∀ x, Continuous (fun t => shift t x)) ∧ (∀ t x, ‖shift t x‖ = ‖x‖) ∧
    (∀ x, ‖x‖^2 ≤ (∫ t in (0:ℝ)..4, ‖sensor (shift t x)‖^2) ∧
      (∫ t in (0:ℝ)..4, ‖sensor (shift t x)‖^2) ≤ 4*‖x‖^2) ∧
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ ∫ t in (0:ℝ)..1, ‖sensor (shift t x)‖^2 := by
  refine ⟨?_,group_law,strong,isometry,long_record,?_⟩
  · intro x
    apply Lp.ext
    simpa using trans 0 x
  · rintro ⟨a,ha,h⟩
    obtain ⟨x,hx,hz⟩ := short_record
    have lo := h x
    rw [hx,hz,one_pow,mul_one] at lo
    exact ha.not_ge lo
#print axioms long_record
#print axioms short_record
#print axioms translation_counterexample
end
end Sampling.Transport
end ProofsShift

/-! ## Decoder -/
section ProofsDecoder
namespace Sampling
section Universal
variable {𝕜 E Y P : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [CompleteSpace P]

/-- Sharp linear recovery from arbitrary Hilbert measurements. No closed
range assumption. No boundedness of the two model maps is needed. -/
theorem linear_recovery (A : E →ₗ[𝕜] Y) (T : E →ₗ[𝕜] P) {K : ℝ} (hk : 0 ≤ K) :
    (∃ R : Y →L[𝕜] P, ‖R‖ ≤ K ∧ ∀ x, R (A x) = T x) ↔
      ∀ x, ‖T x‖ ≤ K*‖A x‖ := by
  constructor
  · rintro ⟨R,h,e⟩ x
    rw [← e x]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  intro low
  let M := (LinearMap.range A).topologicalClosure
  haveI : CompleteSpace M := (LinearMap.range A).isClosed_topologicalClosure.completeSpace_coe
  let e : E →ₗ[𝕜] M := A.codRestrict M (fun x =>
    (LinearMap.range A).le_topologicalClosure ⟨x,rfl⟩)
  have dense : DenseRange e := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp
      (show (y:Y) ∈ closure (Set.range A) from y.property) ε he
    exact ⟨e x,⟨x,rfl⟩,hx⟩
  have dom : ∀ x, ‖T x‖ ≤ K*‖e x‖ := low
  have le := LinearMap.opNorm_extendOfNorm_le dense hk dom
  refine ⟨(T.extendOfNorm e).comp M.orthogonalProjection,?_,fun x => ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul le M.orthogonalProjection_norm_le (norm_nonneg M.orthogonalProjection) hk).trans (mul_one K).le)
  · change T.extendOfNorm e (M.orthogonalProjection (e x : Y)) = T x
    rw [M.orthogonalProjection_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq dense ⟨K,dom⟩ x

/-- Optimality even against nonlinear maps that claim the same robust
error estimate. Zero input forces exactness at zero data. -/
theorem robust_recovery (A : E →ₗ[𝕜] Y) (T : E →ₗ[𝕜] P) {K : ℝ} (hk : 0 ≤ K) :
    (∃ F : Y → P, ∀ x y, ‖F y - T x‖ ≤ K*‖y-A x‖) ↔
      ∃ R : Y →L[𝕜] P, ‖R‖ ≤ K ∧ ∀ x, R (A x) = T x := by
  constructor
  · rintro ⟨F,h⟩
    have hz : F 0 = 0 := by simpa using h 0 0
    apply (linear_recovery A T hk).mpr
    intro x
    simpa [hz] using h x 0
  · rintro ⟨R,le,exactR⟩
    refine ⟨R,fun x y => ?_⟩
    rw [← exactR x,← map_sub]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
#print axioms linear_recovery
#print axioms robust_recovery
end Universal

section Orbits
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
open scoped InnerProductSpace
theorem orbit_cut_iff (v : I → H) (D : Set H) (hd : Dense D) :
    SumFrame (fun i x => ‖⟪v i, x⟫_ℂ‖^2) ↔
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    (∀ F : Finset I, ∀ x ∈ D, ∑ i ∈ F, ‖⟪v i, x⟫_ℂ‖^2 ≤ B*‖x‖^2) ∧
    ∀ K : Set H, IsCompact K → K ⊆ D → (0:H) ∉ K →
      ∃ F : Finset I, ∀ x ∈ K, a*‖x‖^2 ≤ ∑ i ∈ F, ‖⟪v i, x⟫_ℂ‖^2 := by
  exact compact_cut_iff (fun i => (innerSL ℂ (v i)).restrictScalars ℝ) D hd
#print axioms orbit_cut_iff
end Orbits
end Sampling


namespace Sampling
/-- Exact robust recovery for arbitrary, even nonlinear, models with real
coordinate targets in supremum loss. An unattainable record is harmless. -/
theorem minimax_iff {E I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : E → Y) (T : E → I → ℝ) (δ R : ℝ) :
    (∃ F : Y → I → ℝ, ∀ x y, ‖y-A x‖ ≤ δ → ∀ i, |F y i-T x i| ≤ R) ↔
    ∀ x z, ‖A x-A z‖ ≤ 2*δ → ∀ i, |T x i-T z i| ≤ 2*R := by
  classical
  constructor
  · rintro ⟨F,h⟩ x z he i
    let y := (2:ℝ)⁻¹ • (A x+A z)
    have a : y - A z = (2:ℝ)⁻¹ • (A x-A z) := by
      apply (smul_right_injective Y (by norm_num : (2:ℝ) ≠ 0))
      dsimp only [y]
      rw [smul_sub,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
        smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),two_smul]
      abel
    have b : ‖y-A z‖ ≤ δ := by
      rw [a,norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    have c : ‖y-A x‖ ≤ δ := by
      have eq : y - A x = -(y-A z) := by
        rw [show y-A x = (y-A z) - (A x-A z) by abel]
        have e : A x - A z = (2:ℝ) • (y-A z) := by
          rw [a,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
        rw [e,two_smul]
        abel
      rwa [eq,norm_neg]
    have a1 := abs_le.mp (h x y c i)
    have a2 := abs_le.mp (h z y b i)
    rw [abs_le]
    constructor <;> linarith
  intro h
  have center (y : Y) (i : I) : ∃ v, ∀ x, ‖y-A x‖ ≤ δ → |v-T x i| ≤ R := by
    let S := {w : ℝ | ∃ x, ‖y-A x‖ ≤ δ ∧ T x i = w}
    by_cases ne : S.Nonempty
    · have diam : ∀ a ∈ S, ∀ b ∈ S, |a-b| ≤ 2*R := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
        apply h x z _ i
        rw [norm_sub_rev] at hx
        linarith [norm_sub_le_norm_sub_add_norm_sub (A x) y (A z)]
      obtain ⟨v,hv⟩ := scalar_upper S ne R diam
      exact ⟨v,fun x hx => hv _ ⟨x,hx,rfl⟩⟩
    exact ⟨0,fun x hx => False.elim (ne ⟨_,x,hx,rfl⟩)⟩
  choose F hf using center
  exact ⟨F,fun x y hx i => hf y i x hx⟩
#print axioms minimax_iff
end Sampling
end ProofsDecoder

/-! ## Lift -/
section ProofsLift
open Filter Topology
open scoped NNReal
namespace Sampling

variable {X W Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Period blocks may represent samples on a discrete clock or observed
segments of a continuous trajectory. The starting state is arbitrary. -/
theorem lifted_recovery (S : X →L[ℝ] X) (B : W →L[ℝ] X) (C : X →L[ℝ] Y)
    (D : W →L[ℝ] Y) (hs : ‖S‖ < 1) {K : ℝ} (hk : 0 ≤ K) :
    (∃ R : Y →L[ℝ] W, ‖R‖ ≤ K ∧
      ∀ (x : ℕ → X) (u : ℕ → W) (p : W), (∀ n, x (n+1) = S (x n)+B (u n)) →
      Tendsto u atTop (𝓝 p) → ∃ y : Y,
        Tendsto (fun n => C (x n)+D (u n)) atTop (𝓝 y) ∧ R y = p) ↔
    ∀ x p, x = S x+B p → ‖p‖ ≤ K*‖C x+D p‖ := by
  constructor
  · rintro ⟨R,le,h⟩ z p hz
    obtain ⟨y,hy,hp⟩ := h (fun _ => z) (fun _ => p) p (fun _ => hz) tendsto_const_nhds
    have eq : y = C z + D p := tendsto_nhds_unique hy tendsto_const_nhds
    have bound := (R.le_opNorm y).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
    rwa [hp,eq] at bound
  intro low
  obtain ⟨Z,fixed,_,unique⟩ := response_family S B ‖S‖₊
    (show ‖S‖₊ < 1 from hs) S.lipschitz
  let J : W →ₗ[ℝ] X := {
    toFun := Z
    map_add' := by
      intro v w
      symm
      apply unique
      rw [map_add,map_add,add_add_add_comm,← fixed,← fixed]
    map_smul' := by
      intro a v
      change Z (a • v) = a • Z v
      symm
      apply unique
      rw [map_smul,map_smul,← smul_add,← fixed]
    }
  let T := C.toLinearMap.comp J + D.toLinearMap
  obtain ⟨R,hR,e⟩ := (linear_recovery T (LinearMap.id : W →ₗ[ℝ] W) hk).mpr
    (fun p => low (Z p) p (fixed p))
  refine ⟨R,hR,?_⟩
  intro x u p recu hu
  have vanish : Tendsto (fun n => ‖B (u n) - B p‖) atTop (𝓝 0) := by
    simpa using (((B.continuous.tendsto p).comp hu).sub_const (B p)).norm
  have step (n : ℕ) : ‖x (n+1)-Z p‖ ≤ ‖S‖ * ‖x n-Z p‖ + ‖B (u n)-B p‖ := by
    have id : x (n+1)-Z p = S (x n-Z p)+(B (u n)-B p) := by
      rw [recu,map_sub,← add_sub_add_comm,← fixed]
    rw [id]
    exact (norm_add_le _ _).trans (add_le_add (S.le_opNorm _) le_rfl)
  have tx : Tendsto x atTop (𝓝 (Z p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact decaying_input _ _ (norm_nonneg _) hs (fun n => norm_nonneg _) step vanish
  exact ⟨T p,((C.continuous.tendsto _).comp tx).add ((D.continuous.tendsto _).comp hu),e p⟩
#print axioms lifted_recovery
end Sampling
end ProofsLift

/-! ## Profiles -/
section ProofsProfiles
namespace Sampling
open Filter Topology
section Profiles
variable {T V : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    [MetricSpace V]

/-- Total boundedness of the translates, expressed by finitely many colours. -/
def TranslateNet (p : T → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ c : T → Fin m,
    ∀ i j, c i = c j → ∀ t, dist (p (t+i)) (p (t+j)) ≤ ε

/-- Two Bohr profiles revisit any values together arbitrarily far out.
Choose a representative of every occupied colour pair. -/
theorem joint_return {p q : T → V} (hp : TranslateNet p) (hq : TranslateNet q)
    (t N : T) {ε : ℝ} (he : 0 < ε) :
    ∃ s, N ≤ s ∧ dist (p t) (p s) ≤ ε ∧ dist (q t) (q s) ≤ ε := by
  classical
  obtain ⟨m,c,hc⟩ := hp ε he
  obtain ⟨n,d,hd⟩ := hq ε he
  let f := fun i => (c i,d i)
  let g : Set.range f → T := fun a => Classical.choose a.2
  have key (i : T) : f (g ⟨f i,i,rfl⟩) = f i := Classical.choose_spec
    (show ∃ j, f j = (⟨f i,i,rfl⟩ : Set.range f).val from (⟨f i,i,rfl⟩ : Set.range f).2)
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  let i := N-t+M
  let j := g ⟨f i,i,rfl⟩
  have hj : j ≤ M := hM ⟨_,rfl⟩
  have ne : N ≤ t-j+i := by
    calc
      N = t-M+i := by unfold i; abel
      _ ≤ _ := add_le_add_left (sub_le_sub_left hj t) _
  refine ⟨t-j+i,ne,?_,?_⟩
  · simpa only [sub_add_cancel] using hc j i (congrArg Prod.fst (key i)) (t-j)
  · simpa only [sub_add_cancel] using hd j i (congrArg Prod.snd (key i)) (t-j)

/-- A tail estimate on asymptotic profiles extends, at the identical
constant, to the entire two-sided profile. Works for both integers and reals. -/
theorem extract_profile {p q : T → V} (hp : TranslateNet p) (hq : TranslateNet q)
    {D : ℝ} (tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, dist (p t) (q t) ≤ D+ε) :
    ∀ t, dist (p t) (q t) ≤ D := by
  intro t
  by_contra! gt
  let ε := (dist (p t) (q t) - D)/4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tail ε he)
  obtain ⟨s,hs,sp,sq⟩ := joint_return hp hq t N he
  rw [dist_comm] at sq
  have h := hN s hs
  unfold ε at sp sq h
  linarith [dist_triangle (p t) (p s) (q t),dist_triangle (p s) (q s) (q t)]

/-- A single data record, allowing arbitrary and nondecaying uniform
errors in addition to transients. -/
theorem profile_radius {p q y : T → V} (hp : TranslateNet p) (hq : TranslateNet q)
    {a b : ℝ}
    (py : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, dist (p t) (y t) ≤ a+ε)
    (qy : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, dist (q t) (y t) ≤ b+ε) :
    ∀ t, dist (p t) (q t) ≤ a+b := by
  apply extract_profile hp hq
  intro ε he
  filter_upwards [py (ε/2) (half_pos he), qy (ε/2) (half_pos he)] with t ht kt
  rw [dist_comm] at kt
  linarith [dist_triangle (p t) (y t) (q t)]
#print axioms joint_return
#print axioms extract_profile
#print axioms profile_radius
end Profiles
end Sampling

namespace Sampling
open Filter Topology
section Observer
variable {H W Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The recursion only requires contraction of the unobserved correction.
The driving nonlinear map itself may be expansive. -/
theorem causal_observer (F : H → H) (B : W →L[ℝ] H) (C : H →L[ℝ] Y)
    (L : Y →L[ℝ] W) (left : ∀ w, L (C (B w)) = w)
    {ρ K σ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (hk : 0 ≤ K) (hs : 0 ≤ σ)
    (stable : ∀ v x, ‖(F v - B (L (C (F v)))) - (F x - B (L (C (F x))))‖ ≤ ρ * ‖v-x‖)
    (gain : ∀ v x, ‖L (C (F v)) - L (C (F x))‖ ≤ K * ‖v-x‖)
    (x z : ℕ → H) (u : ℕ → W) (y : ℕ → Y)
    (trueStep : ∀ n, x (n+1) = F (x n) + B (u n))
    (data : ∀ n, ‖y (n+1) - C (x (n+1))‖ ≤ σ)
    (step : ∀ n, z (n+1) = F (z n) + B (L (y (n+1) - C (F (z n))))) :
    ∀ n, ‖L (y (n+1) - C (F (z n))) - u n‖ ≤
      K * (ρ^n * ‖z 0-x 0‖ + ‖B‖ * (‖L‖ * σ)/(1-ρ)) + ‖L‖ * σ := by
  let d := fun n => L (y (n+1) - C (x (n+1)))
  let e := fun n => ‖z n - x n‖
  have noise (n : ℕ) : ‖d n‖ ≤ ‖L‖ * σ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (data n) (norm_nonneg _))
  have err (n : ℕ) : L (y (n+1) - C (F (z n))) - u n =
      L (C (F (x n))) - L (C (F (z n))) + d n := by
    unfold d
    rw [trueStep,map_add,map_sub,map_sub,map_add,left]
    abel
  have recur (n : ℕ) : e (n+1) ≤ ρ * e n + ‖B‖ * (‖L‖ * σ) := by
    have id : z (n+1) - x (n+1) =
        ((F (z n) - B (L (C (F (z n))))) - (F (x n) - B (L (C (F (x n)))))) +
        B (d n) := by
      rw [step, trueStep,add_sub_add_comm,← map_sub,err,map_add,map_sub]
      abel
    unfold e
    rw [id]
    exact (norm_add_le _ _).trans (add_le_add (stable _ _)
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (noise n) (norm_nonneg _))))
  have hp := sub_pos.mpr hr'
  have bound (n : ℕ) : e n ≤ ρ^n * e 0 + ‖B‖ * (‖L‖*σ)/(1-ρ) := by
    have h := suffix_bound e 0 hr (show 0 ≤ ‖B‖ * (‖L‖*σ)/(1-ρ) by positivity)
      (fun k => by rw [zero_add,mul_div_cancel₀ _ hp.ne']; exact recur k) n
    rwa [zero_add] at h
  intro n
  rw [err]
  have g := gain (x n) (z n)
  rw [norm_sub_rev (x n)] at g
  exact (norm_add_le _ _).trans (add_le_add
    (g.trans (mul_le_mul_of_nonneg_left (bound n) hk)) (noise n))
#print axioms causal_observer
end Observer
end Sampling
end ProofsProfiles

/-! ## Asymptotic -/
section ProofsAsymptotic
namespace Sampling
open Filter Topology
variable {H W Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- From one-sided data with arbitrary start to the entire two-sided
profile. Profile selection need not be causal. Its input estimate is causal. -/
theorem asymptotic_decoder (F : H → H) (B : W →L[ℝ] H) (C : H →L[ℝ] Y)
    (L : Y →L[ℝ] W) (left : ∀ w, L (C (B w)) = w)
    {ρ K σ δ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (hk : 0 ≤ K) (hs : 0 ≤ σ)
    (stable : ∀ v x, ‖(F v - B (L (C (F v)))) - (F x - B (L (C (F x))))‖ ≤ ρ * ‖v-x‖)
    (gain : ∀ v x, ‖L (C (F v)) - L (C (F x))‖ ≤ K * ‖v-x‖) :
    ∃ R : (ℕ → Y) → ℤ → W,
    ∀ (x : ℕ → H) (u : ℕ → W) (y : ℕ → Y) (p : ℤ → W), TranslateNet p →
    (∀ n, x (n+1) = F (x n) + B (u n)) →
    (∀ n, ‖y (n+1) - C (x (n+1))‖ ≤ σ) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, dist (p n) (u n) ≤ δ+ε) →
    ∀ t, dist (R y t) (p t) ≤ 2*(δ + K*(‖B‖*(‖L‖*σ)/(1-ρ)) + ‖L‖*σ) := by
  classical
  let z (y : ℕ → Y) : ℕ → H := Nat.rec 0
    (fun n v => F v + B (L (y (n+1) - C (F v))))
  let fit (y : ℕ → Y) (n : ℕ) := L (y (n+1) - C (F (z y n)))
  let D := δ + K*(‖B‖*(‖L‖*σ)/(1-ρ)) + ‖L‖*σ
  let Good := fun (y : ℕ → Y) (q : ℤ → W) => TranslateNet q ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℤ in atTop, dist (q t) (fit y t.toNat) ≤ D+ε
  have chooseFit (y : ℕ → Y) : ∃ q, (∃ p, Good y p) → Good y q := by
    by_cases he : ∃ p, Good y p
    · obtain ⟨p,hp⟩ := he
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => False.elim (he h)⟩
  choose R hR using chooseFit
  refine ⟨R,?_⟩
  intro x u y p hp dyn noise tail t
  have bound := causal_observer F B C L left hr hr' hk hs stable gain x (z y) u y dyn noise
    (fun n => rfl)
  have good : Good y p := by
    refine ⟨hp,?_⟩
    intro ε he
    have ht : Tendsto (fun n : ℕ => K*(ρ^n * ‖z y 0-x 0‖)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const
        ‖z y 0-x 0‖).const_mul K
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((tail (ε/2) (half_pos he)).and (ht.eventually (gt_mem_nhds (half_pos he))))
    apply eventually_atTop.2
    refine ⟨N,fun s hns => ?_⟩
    have hh := hN s.toNat (by omega)
    obtain ⟨h1,h2⟩ := hh
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ s)] at h1
    have b : dist (u s.toNat) (fit y s.toNat) ≤
        K*(ρ^s.toNat * ‖z y 0-x 0‖ + ‖B‖*(‖L‖*σ)/(1-ρ)) + ‖L‖*σ := by
      rw [dist_comm,dist_eq_norm]
      exact bound _
    apply (dist_triangle _ (u s.toNat) _).trans
    unfold D
    linarith
  obtain ⟨h₁,h₂⟩ := hR y ⟨p,good⟩
  rw [two_mul]
  exact profile_radius (y := fun t : ℤ => fit y t.toNat) h₁ hp h₂ good.2 t
#print axioms asymptotic_decoder
end Sampling
end ProofsAsymptotic

/-! ## ContinuousSource -/
section ProofsContinuousSource
namespace Sampling
open MeasureTheory Set

/-- Right observation at +s or negated left observation at -s.
The state at the centre contributes with opposite signs. -/
def HalfRecord (h K σ b v : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = v ∧
    (∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h, |f s-f t| ≤ K*|s-t|) ∧
    ∀ s ∈ Icc 0 h, |y s - (b + ∫ t in (0:ℝ)..s, f t)| ≤ σ

theorem half_record_error {h K σ b v : ℝ} {y : ℝ → ℝ} (hh : 0 < h)
    (model : HalfRecord h K σ b v y) :
    |y h-b-h*v| ≤ σ + K*h^2/2 := by
  obtain ⟨f,hf,hv,lip,fit⟩ := model
  have bound : ‖∫ t in (0:ℝ)..h, f t-v‖ ≤ ∫ t in (0:ℝ)..h, K*t := by
    apply intervalIntegral.norm_integral_le_of_norm_le hh.le _
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    apply Filter.Eventually.of_forall
    intro t ht
    have a := lip t ⟨ht.1.le,ht.2⟩ 0 ⟨le_rfl,hh.le⟩
    simpa only [Real.norm_eq_abs,hv, sub_zero,abs_of_nonneg ht.1.le] using a
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,Real.norm_eq_abs,
    intervalIntegral.integral_const_mul,integral_id] at bound
  have u := abs_le.mp (fit h ⟨hh.le,le_rfl⟩)
  have w := abs_le.mp bound
  rw [abs_le]
  constructor <;> linarith

/-- Exact minimax loss in a full symmetric window for a scalar integrator
with unknown initial condition and bounded uniform observation error.
Here σ = K h²/2, so the optimum K h also equals sqrt(2 K σ). -/
theorem continuous_minimax {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (R : ℝ) :
    (∃ F : (ℝ → ℝ) → (ℝ → ℝ) → ℝ,
      ∀ (y z : ℝ → ℝ) (b v : ℝ),
        HalfRecord h K (K*h^2/2) b v y →
        HalfRecord h K (K*h^2/2) (-b) v z → |F y z-v| ≤ R) ↔ K*h ≤ R := by
  constructor
  · rintro ⟨F,hF⟩
    have make (a : ℝ) (ha : |a| = K) :
        HalfRecord h K (K*h^2/2) 0 (a*h) 0 := by
      refine ⟨fun t => a*(h-t),by fun_prop,by simp,?_,?_⟩
      · intro s _ t _
        rw [show a*(h-s)-a*(h-t) = a * -(s-t) by ring,abs_mul,ha,abs_neg]
      · intro s hs
        rw [Pi.zero_apply,zero_add,zero_sub,abs_neg,intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
          intervalIntegral.integral_const,smul_eq_mul,integral_id,abs_mul,ha]
        rw [abs_of_nonneg (by nlinarith [hs.1,hs.2] :
          0 ≤ (s-0)*h-(s^2-(0:ℝ)^2)/2)]
        nlinarith [mul_nonneg hk (sq_nonneg (s-h))]
    have p := make K (abs_of_nonneg hk)
    have n := make (-K) (by rw [abs_neg,abs_of_nonneg hk])
    have a := abs_le.mp (hF 0 0 0 _ p (by simpa using p))
    have b := abs_le.mp (hF 0 0 0 _ n (by simpa using n))
    linarith
  intro lower
  refine ⟨fun y z => (y h+z h)/(2*h),?_⟩
  intro y z b v w u
  have a := abs_le.mp (half_record_error hh w)
  have c := abs_le.mp (half_record_error hh u)
  apply le_trans _ lower
  rw [abs_le]
  have hpos : 0 < 2*h := by positivity
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hpos]
    linarith
#print axioms half_record_error
#print axioms continuous_minimax
end Sampling
end ProofsContinuousSource

/-! ## Optimal -/
section ProofsOptimal
namespace Sampling
open Finset
section Robust
variable {I : Type*} [Fintype I] [DecidableEq I]

def Fits (r : ℕ) (D e : ℝ) (y u : I → ℝ) : Prop :=
  ∃ (S : Finset I) (b : I → ℝ), S.card ≤ r ∧ (∀ i, i ∉ S → u i = 0) ∧
    (∀ i k, ‖b i-b k‖ ≤ D) ∧ ∀ i, ‖y i-b i-u i‖ ≤ e

/-- The entire set of achievable worst-case error bounds is a closed ray. -/
theorem sharp_radius (j : I) {r : ℕ} (hr : 1 ≤ r) (sz : 2*r < Fintype.card I)
    {D e : ℝ} (hd : 0 ≤ D) (he : 0 ≤ e) (R : ℝ) :
    (∃ A : (I → ℝ) → I → ℝ, ∀ y u, Fits r D e y u → ∀ i, |A y i-u i| ≤ R) ↔
      D+2*e ≤ R := by
  classical
  constructor
  · rintro ⟨A,h⟩
    obtain ⟨b,u,s,d,f,lo⟩ := scalar_lower j D e hd he (A 0 j)
    apply lo.trans
    apply h 0 u _ j
    exact ⟨{j},b,by simpa using hr,fun i hi => s i (by simpa using hi),
      fun i k => by simpa [Real.norm_eq_abs] using d i k,
      fun i => by simpa [Real.norm_eq_abs] using f i⟩
  intro h
  have center (y : I → ℝ) (i : I) : ∃ z : ℝ, ∀ u, Fits r D e y u → |z-u i| ≤ R := by
    let V := {w : ℝ | ∃ u : I → ℝ, Fits r D e y u ∧ u i = w}
    by_cases hv : V.Nonempty
    · have diam : ∀ v ∈ V, ∀ w ∈ V, |v-w| ≤ 2*R := by
        rintro _ ⟨u,⟨S,b,s,a,p,f⟩,rfl⟩ _ ⟨v,⟨T,c,t,d,q,g⟩,rfl⟩
        have en := burst_stability S T (by omega) y b c u v D e a d p q f g i
        rw [Real.norm_eq_abs] at en
        linarith
      obtain ⟨z,hz⟩ := scalar_upper V hv R diam
      exact ⟨z,fun u hu => hz _ ⟨u,hu,rfl⟩⟩
    · exact ⟨0,fun u hu => False.elim (hv ⟨u i,u,hu,rfl⟩)⟩
  choose A ha using center
  exact ⟨A,fun y u hu i => ha y i u hu⟩
#print axioms sharp_radius
end Robust

section Phase
variable {X W I : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] [DecidableEq I]

theorem normalized_phase_iff (M : X →ₗ[ℝ] (I → ℝ)) (P : X →ₗ[ℝ] W) (A : ℝ) :
    (∀ x y, A * min (‖P (x-y)‖^2) (‖P (x+y)‖^2) ≤
      ∑ i, (|M x i| - |M y i|)^2) ↔
    (∀ u v, ‖P u‖ = 1 → ‖P v‖ = 1 → ∀ S : Finset I,
      A ≤ ∑ i, if i ∈ S then (M u i)^2 else (M v i)^2) := by
  rw [phase_stability_iff]
  constructor
  · intro h u v hu hv S
    simpa [hu,hv] using h u v S
  intro h u v S
  let m := min (‖P u‖^2) (‖P v‖^2)
  have hm : 0 ≤ m := le_min (sq_nonneg _) (sq_nonneg _)
  have pos : 0 ≤ ∑ i, if i ∈ S then (M u i)^2 else (M v i)^2 :=
    sum_nonneg fun i _ => by split <;> exact sq_nonneg _
  by_cases hz : m = 0
  · change A*m ≤ _
    rwa [hz,mul_zero]
  have normed (x : X) (hx : m ≤ ‖P x‖^2) : ‖P (‖P x‖⁻¹ • x)‖ = 1 := by
    have hn : ‖P x‖ ≠ 0 := fun e => hz (le_antisymm (by simpa [e] using hx) hm)
    rw [map_smul, norm_smul, Real.norm_eq_abs,abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have reduce (x : X) (hx : m ≤ ‖P x‖^2) (i : I) :
      (M (‖P x‖⁻¹ • x) i)^2 * m ≤ (M x i)^2 := by
    have hn : ‖P x‖ ≠ 0 := fun e => hz (le_antisymm (by simpa [e] using hx) hm)
    apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    rw [map_smul, Pi.smul_apply,smul_eq_mul,mul_pow, mul_comm (‖P x‖⁻¹^2),
      mul_assoc,← mul_pow,inv_mul_cancel₀ hn,one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_right
    (h _ _ (normed u (min_le_left _ _)) (normed v (min_le_right _ _)) S) hm).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  split
  · exact reduce u (min_le_left _ _) i
  · exact reduce v (min_le_right _ _) i
#print axioms normalized_phase_iff
end Phase
end Sampling
end ProofsOptimal

/-! ## PhaseBest -/
section ProofsPhaseBest
namespace Sampling
open Finset
variable {X W I : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] [DecidableEq I]

/-- The squared best constant is attained as a stability bound even if
the normalized trial vectors realizing the infimum do not exist. -/
theorem phase_optimum (M : X →ₗ[ℝ] (I → ℝ)) (P : X →ₗ[ℝ] W) (hp : P ≠ 0) :
    IsGreatest {A : ℝ | ∀ x y, A * min (‖P (x-y)‖^2) (‖P (x+y)‖^2) ≤
      ∑ i, (|M x i| - |M y i|)^2}
    (sInf {a : ℝ | ∃ u v, ‖P u‖ = 1 ∧ ‖P v‖ = 1 ∧ ∃ S : Finset I,
      a = ∑ i, if i ∈ S then (M u i)^2 else (M v i)^2}) := by
  let T := {a : ℝ | ∃ u v, ‖P u‖ = 1 ∧ ‖P v‖ = 1 ∧ ∃ S : Finset I,
      a = ∑ i, if i ∈ S then (M u i)^2 else (M v i)^2}
  have lower : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,v,_,_,S,rfl⟩
    apply sum_nonneg
    intro i _
    split <;> exact sq_nonneg _
  have ne : T.Nonempty := by
    have existsx : ∃ x, P x ≠ 0 := by
      by_contra! no
      exact hp (LinearMap.ext fun x => no x)
    obtain ⟨x,hx⟩ := existsx
    let u := ‖P x‖⁻¹ • x
    have unit : ‖P u‖ = 1 := by
      unfold u
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    exact ⟨_,u,u,unit,unit,∅,rfl⟩
  constructor
  · apply (normalized_phase_iff M P (sInf T)).mpr
    exact fun u v hu hv S => csInf_le lower ⟨u,v,hu,hv,S,rfl⟩
  · intro A h
    apply le_csInf ne
    rintro _ ⟨u,v,hu,hv,S,rfl⟩
    exact (normalized_phase_iff M P A).mp h u v hu hv S
#print axioms phase_optimum
end Sampling
end ProofsPhaseBest

/-! ## Differences -/
section ProofsDifferences
namespace Sampling
open Set Finset
section Geometry
variable {I : Type*} [DecidableEq I]

/-- Any one representative time from each occupied bin suffices. -/
theorem spaced_count (S : Finset I) (t : I → ℝ) (γ : ℝ) (hg : 0 ≤ γ)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → γ ≤ |t i-t j|)
    (a b : ℝ) (hab : a ≤ b) (inside : ∀ i ∈ S, t i ∈ Icc a b) :
    (S.card:ℝ)*γ ≤ b-a+γ := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi,top⟩ := S.exists_max_image t ne
      by_cases other : (S.erase i).Nonempty
      · have ins (j : I) (hj : j ∈ S.erase i) : t j ∈ Icc a (t i-γ) := by
          obtain ⟨hne,hs⟩ := mem_erase.mp hj
          have g := gap i hi j hs (Ne.symm hne)
          rw [abs_of_nonneg (sub_nonneg.mpr (top j hs))] at g
          exact ⟨(inside j hs).1,by linarith⟩
        obtain ⟨j,hj⟩ := other
        have low := (ins j hj).1.trans (ins j hj).2
        have bound := ih (S.erase i) (erase_ssubset hi)
          (fun v hv w hw => gap v (mem_of_mem_erase hv) w (mem_of_mem_erase hw))
          (t i-γ) low ins
        have card : ((S.erase i).card:ℝ) + 1 = S.card := by
          exact_mod_cast card_erase_add_one hi
        rw [← card,add_mul,one_mul]
        linarith [(inside i hi).2]
      · have c := card_erase_add_one hi
        rw [Finset.not_nonempty_iff_eq_empty.mp other,Finset.card_empty,zero_add] at c
        rw [← c,Nat.cast_one,one_mul]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero,zero_mul]
      linarith

theorem clean_majority (S : Finset I) (t : I → ℝ) (γ β a : ℝ) (L : ℕ)
    (hg : 0 < γ) (hb : 0 ≤ β) (size : 2*γ < L*(γ-2*β))
    (gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → γ ≤ |t i-t j|)
    (inside : ∀ i ∈ S, t i ∈ Icc a (a+L*β)) : 2*S.card < L := by
  have bound := spaced_count S t γ hg.le gap a (a+L*β) (by nlinarith) inside
  have le : 2*(S.card:ℝ) < L := by
    apply lt_of_mul_lt_mul_right _ hg.le
    linarith
  exact_mod_cast le
#print axioms spaced_count
#print axioms clean_majority
end Geometry

section Diff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def difference (β : ℝ) : ℕ → (ℝ → V) → ℝ → V
  | 0, f => f
  | n+1, f => difference β n (fun t => f (t+β) - f t)

/-- Local forward-difference estimate using only the derivative on the
actual interval, including vector-valued backgrounds. -/
theorem smooth_difference (k : ℕ) (f : ℕ → ℝ → V) {β : ℝ} (hb : 0 ≤ β)
    (a M : ℝ)
    (der : ∀ j < k, ∀ t ∈ Icc a (a+k*β), HasDerivAt (f j) (f (j+1) t) t)
    (bound : ∀ t ∈ Icc a (a+k*β), ‖f k t‖ ≤ M) :
    ‖difference β k (f 0) a‖ ≤ M*β^k := by
  induction k generalizing f M with
  | zero => simpa [difference] using bound a (by simp)
  | succ k ih =>
    let g := fun j t => f j (t+β) - f j t
    have left (t : ℝ) (ht : t ∈ Icc a (a+k*β)) : t ∈ Icc a (a+(↑(k+1:ℕ):ℝ)*β) := by
      rw [Nat.cast_succ]
      exact ⟨ht.1,by linarith [ht.2]⟩
    have right (t : ℝ) (ht : t ∈ Icc a (a+k*β)) :
        t+β ∈ Icc a (a+(↑(k+1:ℕ):ℝ)*β) := by
      rw [Nat.cast_succ]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hder : ∀ j < k, ∀ t ∈ Icc a (a+k*β), HasDerivAt (g j) (g (j+1) t) t := by
      intro j hj t ht
      have h := (der j (by omega) _ (right t ht)).scomp t ((hasDerivAt_id' t).add_const β)
      simpa only [Function.comp_def,one_smul] using
        h.sub (der j (by omega) _ (left t ht))
    have hbnd (t : ℝ) (ht : t ∈ Icc a (a+k*β)) : ‖g k t‖ ≤ M*β := by
      have inc : Icc t (t+β) ⊆ Icc a (a+(↑(k+1:ℕ):ℝ)*β) :=
        Icc_subset_Icc ht.1 (right t ht).2
      have m := norm_image_sub_le_of_norm_deriv_le_segment' (f := f k) (f' := f (k+1))
        (fun s hs => (der k (by omega) s (inc hs)).hasDerivWithinAt)
        (fun s hs => bound s (inc ⟨hs.1,hs.2.le⟩)) (t+β) ⟨by linarith,le_rfl⟩
      rw [add_sub_cancel_left] at m
      exact m
    rw [difference,pow_succ,show M*(β^k*β) = M*β*β^k by ring]
    exact ih g _ hder hbnd
#print axioms smooth_difference
end Diff
end Sampling
end ProofsDifferences

/-! ## Collision -/
section ProofsCollision
open Set MeasureTheory
namespace Sampling

def BinGap (β γ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ i j, i < j → u i ≠ 0 → u j ≠ 0 → γ ≤ ((j:ℝ)+1/2)*β - ((i:ℝ)+1/2)*β

/-- Two finite trains with a prescribed separation and exactly equal
grid increments. No upper bound on the background level is imposed. -/
theorem spacing_collision {β K γ : ℝ} (hb : 0 < β) (hk : 0 < K) (hg : γ ≤ 2*β)
    (R : ℝ) :
    ∃ (f : ℝ → ℝ) (u v : ℕ → ℝ),
      Continuous f ∧ (∀ s t, |f s-f t| ≤ K*|s-t|) ∧
      BinGap β γ u ∧ BinGap β γ v ∧
      (∃ N : ℕ, ∀ n ≥ N, u n = 0 ∧ v n = 0) ∧
      (∀ n : ℕ, u n = (∫ t in (n:ℝ)*β..((n:ℝ)+1)*β, f t) + v n) ∧
      R ≤ |u 0-v 0| := by
  let A := R/β+K*β
  let f := fun t : ℝ => max 0 (A-K*t)
  let a := fun n : ℕ => ∫ t in (n:ℝ)*β..((n:ℝ)+1)*β, f t
  let u := fun n : ℕ => if n % 2 = 0 then a n else 0
  let v := fun n : ℕ => if n % 2 = 0 then 0 else -a n
  have ct : Continuous f := by unfold f; fun_prop
  have gap (i j : ℕ) (p : i+2 ≤ j) :
      γ ≤ ((j:ℝ)+1/2)*β - ((i:ℝ)+1/2)*β := by
    have d : (i:ℝ)+2 ≤ j := by exact_mod_cast p
    linarith [mul_le_mul_of_nonneg_right d hb.le]
  refine ⟨f,u,v,ct,?_,?_,?_,?_,?_,?_⟩
  · intro s t
    have abs : |(A-K*s)-(A-K*t)| = K*|s-t| := by
      rw [show A-K*s-(A-K*t) = -K*(s-t) by ring,abs_mul,abs_neg,abs_of_pos hk]
    rw [← abs]
    unfold f
    have d := abs_le.mp (le_refl |(A-K*s)-(A-K*t)|)
    rw [abs_le]
    rw [max_def,max_def]
    split_ifs <;>
      constructor <;> linarith [abs_nonneg ((A-K*s)-(A-K*t))]
  · intro i j lt hi hj
    have p (n : ℕ) (h : u n ≠ 0) : n%2 = 0 := by
      by_contra hn
      exact h (if_neg hn)
    exact gap i j (by have := p i hi; have := p j hj; omega)
  · intro i j lt hi hj
    have p (n : ℕ) (h : v n ≠ 0) : n%2 ≠ 0 := by
      intro hn
      exact h (if_pos hn)
    exact gap i j (by have := p i hi; have := p j hj; omega)
  · obtain ⟨N,hN⟩ := exists_nat_gt (A/(K*β))
    refine ⟨N,fun n hn => ?_⟩
    have cut := (div_lt_iff₀ (mul_pos hk hb)).mp
      (hN.trans_le (Nat.cast_le.mpr hn : (N:ℝ) ≤ n))
    have he : a n = 0 := by
      have eq : a n = ∫ _t in (n:ℝ)*β..((n:ℝ)+1)*β, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith : (n:ℝ)*β ≤ ((n:ℝ)+1)*β)] at ht
        exact max_eq_left (by linarith [mul_le_mul_of_nonneg_left ht.1 hk.le] :
          A-K*t ≤ 0)
      simpa using eq
    simp [u,v,he]
  · intro n
    change u n = a n + v n
    unfold u v
    split <;> ring
  · have h : (∫ _t in (0:ℝ)..β, R/β) ≤ ∫ t in (0:ℝ)..β, f t := by
      apply intervalIntegral.integral_mono_on hb.le intervalIntegrable_const
        (ct.intervalIntegrable _ _)
      intro t ht
      apply le_trans _ (le_max_right _ _)
      unfold A
      linarith [mul_le_mul_of_nonneg_left ht.2 hk.le]
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_div_cancel₀ _ hb.ne'] at h
    simpa [u,v,a] using h.trans (le_abs_self _)
#print axioms spacing_collision
end Sampling
end ProofsCollision

/-! ## Prony -/
section ProofsProny
namespace Sampling
open Finset
section Stability
variable {J : Type*} [DecidableEq J]

/-- Isolate the distinguished node by successive first-order annihilators.
Repeated competing nodes and zero amplitudes require no special case. -/
theorem prony_isolation (s : Finset J) (w : J → ℂ) (z : ℂ)
    (a : ℂ) (b : J → ℂ) (ε : ℝ)
    (h : ∀ n ≤ s.card, ‖a*z^n + ∑ j ∈ s, b j*(w j)^n‖ ≤ ε) :
    ‖a‖ * (∏ j ∈ s, ‖z-w j‖) ≤ ε * (∏ j ∈ s, (1+‖w j‖)) := by
  induction s using Finset.induction_on generalizing a b ε with
  | empty => simpa using h 0 le_rfl
  | @insert j s hj ih =>
    let m := fun n : ℕ => a*z^n + ∑ i ∈ insert j s, b i*(w i)^n
    have eq (n : ℕ) :
        a*(z-w j)*z^n + ∑ i ∈ s, b i*(w i-w j)*(w i)^n =
          m (n+1) - w j*m n := by
      unfold m
      rw [sum_insert hj,sum_insert hj,pow_succ,pow_succ]
      have e : (∑ i ∈ s, b i*(w i-w j)*(w i)^n) =
          (∑ i ∈ s, b i*(w i)^(n+1)) - w j * ∑ i ∈ s, b i*(w i)^n := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      rw [e]
      ring
    rw [card_insert_of_notMem hj] at h
    have t := ih (a*(z-w j)) (fun i => b i*(w i-w j)) (ε*(1+‖w j‖)) (by
      intro n hn
      rw [eq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have u : ‖m n‖ ≤ ε := h n (by omega)
      have v : ‖m (n+1)‖ ≤ ε := h (n+1) (by omega)
      linarith [mul_le_mul_of_nonneg_left u (norm_nonneg (w j))])
    rw [norm_mul,mul_assoc,mul_assoc ε] at t
    rw [prod_insert hj,prod_insert hj]
    exact t

/-- Exact Prony uniqueness for two arbitrary supports is obtained on their
union with missing coefficients set to zero. -/
theorem moment_uniqueness (s : Finset J) (w : J → ℂ) (inj : Set.InjOn w (s : Set J))
    (a b : J → ℂ)
    (h : ∀ n < s.card, ∑ j ∈ s, a j*(w j)^n = ∑ j ∈ s, b j*(w j)^n) :
    ∀ j ∈ s, a j = b j := by
  intro j hj
  have t := prony_isolation (s.erase j) w (w j) (a j-b j) (fun i => a i-b i) 0 (by
    intro n hn
    rw [card_erase_of_mem hj] at hn
    have hn' := card_pos.mpr ⟨j,hj⟩
    have eq := h n (by omega)
    rw [← sub_eq_zero,← sum_sub_distrib,← add_sum_erase _ _ hj] at eq
    simp only [← sub_mul] at eq
    rw [eq,norm_zero])
  rw [zero_mul] at t
  have p : 0 < ∏ i ∈ s.erase j, ‖w j - w i‖ :=
    prod_pos (fun i hi => norm_pos_iff.mpr (sub_ne_zero.mpr (fun e =>
      (mem_erase.mp hi).1 (inj (mem_erase.mp hi).2 hj e.symm))))
  by_contra he
  exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) p).not_ge t
#print axioms prony_isolation
#print axioms moment_uniqueness
end Stability

/-- Error of a fitted recurrence allowing perturbations of the Hankel map
and right-hand side, in any pair of normed spaces. -/
theorem perturbed_fit {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (H K : X →L[ℝ] Y)
    (c d : X) (y z : Y) (σ δ e η : ℝ)
    (low : ∀ x, σ * ‖x‖ ≤ ‖H x‖) (good : δ < σ)
    (op : ‖H-K‖ ≤ δ) (rhs : ‖y-z‖ ≤ e) (exactFit : H c = y) (fit : ‖K d-z‖ ≤ η) :
    ‖d-c‖ ≤ (η + e + δ*‖c‖)/(σ-δ) := by
  have bound (x : X) : ‖H x-K x‖ ≤ δ*‖x‖ :=
    ((H-K).le_opNorm x).trans (mul_le_mul_of_nonneg_right op (norm_nonneg _))
  have a := norm_sub_le (H (d-c)) (K (d-c))
  have b := norm_sub_le (H (d-c) - K (d-c)) (-K (d-c))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at b
  have eq : K (d-c) = ((K d-z) + (z-y)) + (H c-K c) := by
    rw [map_sub,exactFit]
    abel
  have g := (norm_add_le (K d-z + (z-y)) (H c-K c)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add fit
      (by rwa [norm_sub_rev] : ‖z-y‖ ≤ e))) (bound c))
  rw [← eq] at g
  rw [le_div_iff₀ (sub_pos.mpr good)]
  linarith [low (d-c),bound (d-c)]
#print axioms perturbed_fit
end Sampling
end ProofsProny

/-! ## Jets -/
section ProofsJets
namespace Sampling.Jets
open Finset Function
noncomputable section
abbrev Seq := ℕ → ℂ
def diff (z : ℂ) (f : Seq) : Seq := fun n => f (n+1)-z*f n
theorem commute (z w : ℂ) : Function.Commute (diff z) (diff w) := by
  intro f
  funext n
  unfold diff
  ring

theorem vanish (z : ℂ) (d : ℕ) (f : Seq) (kill : (diff z)^[d] f = 0)
    (samples : ∀ n < d, f n = 0) : f = 0 := by
  induction d generalizing f with
  | zero => exact kill
  | succ d ih =>
    rw [iterate_succ_apply] at kill
    have zero := ih (diff z f) kill (by
      intro n hn
      simp only [diff,samples n (by omega),samples (n+1) (by omega),mul_zero,sub_zero])
    funext n
    change f n = 0
    induction n with
    | zero => exact samples 0 (by omega)
    | succ n hi =>
      have q := congrFun zero n
      change f (n+1)-z*f n = 0 at q
      simpa [hi] using q

theorem disjoint (z w : ℂ) (hne : z ≠ w) (d e : ℕ) (f : Seq)
    (kill : (diff z)^[d] f = 0) (off : (diff w)^[e] f = 0) : f = 0 := by
  induction d generalizing e f with
  | zero => exact kill
  | succ d ih =>
    induction e generalizing f with
    | zero => exact off
    | succ e ih' =>
      have hd : ∀ a b : ℂ, ∀ n, (diff a)^[n] f = 0 → (diff a)^[n] (diff b f) = 0 := by
        intro a b n h
        rw [(commute a b).iterate_left n f,h]
        funext i
        simp [diff]
      have x := ih (e+1) (diff z f) (by rwa [← iterate_succ_apply]) (hd w z (e+1) off)
      have y := ih' (diff w f) (hd z w (d+1) kill) (by rwa [← iterate_succ_apply])
      funext n
      change f n = 0
      have t := congrFun x n
      have s := congrFun y n
      change f (n+1) - z * f n = 0 at t
      change f (n+1) - w * f n = 0 at s
      apply (mul_eq_zero.mp (show (z-w)*f n = 0 by
        rw [sub_mul,← sub_eq_zero.mp t,← sub_eq_zero.mp s,sub_self])).resolve_left
      exact sub_ne_zero.mpr hne

variable {I : Type*} [DecidableEq I]
omit [DecidableEq I] in
theorem eliminate (s : Finset I) (z : ℂ) (d k : ℕ) (f : I → Seq)
    (low : ∀ n < k+d, ∑ i ∈ s, f i n = 0) :
    ∀ n < k, ∑ i ∈ s, ((diff z)^[d] (f i)) n = 0 := by
  induction d generalizing f with
  | zero => simpa using low
  | succ d ih =>
    have p := ih (fun i => diff z (f i)) (by
      intro n hn
      simp only [diff,sum_sub_distrib,← mul_sum]
      rw [low _ (by omega),low _ (by omega),mul_zero,sub_zero])
    simpa only [iterate_succ_apply] using p

theorem separate (s : Finset I) (z : I → ℂ) (inj : Set.InjOn z (s : Set I))
    (d : ℕ) (f : I → Seq) (kill : ∀ i ∈ s, (diff (z i))^[d] (f i) = 0)
    (low : ∀ n < s.card*d, ∑ i ∈ s, f i n = 0) : ∀ i ∈ s, f i = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj,add_mul,one_mul] at low
    let g := fun i => (diff (z j))^[d] (f i)
    have gzero : g j = 0 := kill j (mem_insert_self _ _)
    have small (n : ℕ) (hn : n < s.card*d) : ∑ i ∈ s, g i n = 0 := by
      have h : ∑ i ∈ insert j s, g i n = 0 :=
        eliminate (insert j s) (z j) d (s.card*d) f low n hn
      rw [sum_insert hj,gzero,Pi.zero_apply,zero_add] at h
      exact h
    have ker (i : I) (hi : i ∈ s) : (diff (z i))^[d] (g i) = 0 := by
      unfold g
      rw [((commute (z i) (z j)).iterate_left d).iterate_right d (f i),
        kill i (mem_insert_of_mem hi)]
      exact Function.iterate_fixed (show diff (z j) 0 = 0 by funext i; simp [diff]) d
    have hs := ih (fun _ ha _ hb => inj (mem_insert_of_mem ha) (mem_insert_of_mem hb)) g ker small
    have fs (i : I) (hi : i ∈ s) : f i = 0 := by
      have ne : z i ≠ z j := by
        intro e
        have eq := inj (mem_insert_of_mem hi) (mem_insert_self j s) e
        exact hj (eq ▸ hi)
      exact disjoint _ _ ne d d _ (kill i (mem_insert_of_mem hi)) (hs i hi)
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · apply vanish _ d _ (kill i (mem_insert_self _ _))
      intro n hn
      have h := low n (by omega)
      rw [sum_insert hj,sum_eq_zero (fun q hq => congrFun (fs q hq) n),add_zero] at h
      exact h
    · exact fs i h

theorem poly_kill (z : ℂ) (p : Polynomial ℂ) (d : ℕ) (deg : p.natDegree < d) :
    (diff z)^[d] (fun n => z^n*p.eval (n:ℂ)) = 0 := by
  have id (k : ℕ) (n : ℕ) :
      (diff z)^[k] (fun j => z^j*p.eval (j:ℂ)) n =
        z^(n+k) * (fwdDiff (1:ℂ))^[k] p.eval (n:ℂ) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      rw [show ∀ u : Seq, diff z u n = u (n+1)-z*u n from fun _ => rfl]
      rw [ih,ih,show n+1+k = n+k+1 by omega,show n+(k+1)=n+k+1 by omega,
        pow_succ,Nat.cast_succ]
      simp only [fwdDiff]
      ring
  funext n
  rw [id,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg]
  simp

theorem confluent_identification (s : Finset I) (z : I → ℂ)
    (inj : Set.InjOn z (s : Set I)) (nz : ∀ i ∈ s, z i ≠ 0)
    (p q : I → Polynomial ℂ) (d : ℕ)
    (deg : ∀ i ∈ s, (p i - q i).natDegree < d)
    (same : ∀ n < s.card*d, ∑ i ∈ s, z i^n * (p i).eval (n:ℂ) =
                            ∑ i ∈ s, z i^n * (q i).eval (n:ℂ)) :
    ∀ i ∈ s, p i = q i := by
  let f : I → Seq := fun i n => z i^n * (p i-q i).eval (n:ℂ)
  have h := separate s z inj d f (fun i hi => poly_kill _ _ d (deg i hi)) (by
    intro n hn
    simp only [f,Polynomial.eval_sub,mul_sub,sum_sub_distrib,same n hn,sub_self])
  intro i hi
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n,rfl⟩
  have e := congrFun (h i hi) n
  change z i^n * (p i-q i).eval (n:ℂ) = 0 at e
  rw [Polynomial.eval_sub] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero n (nz i hi)))
#print axioms commute
#print axioms vanish
#print axioms disjoint
#print axioms eliminate
#print axioms separate
#print axioms poly_kill
#print axioms confluent_identification
end
end Sampling.Jets



namespace Sampling.Jets
open Finset Polynomial
noncomputable section
variable {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Polynomial in the zero-based moment index n. Here the frequency
of the (n+1)-st moment is β*(n+1). -/
def ratePoly (β : ℂ) (α a : J → ℂ) : ℂ[X] :=
  ∑ j : J, C (a j) * ∏ l ∈ univ.erase j, (C β * X + C (β+α l))

theorem rate_degree (β : ℂ) (α a : J → ℂ) :
    (ratePoly β α a).natDegree ≤ Fintype.card J - 1 := by
  unfold ratePoly
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have e : ∀ l : J, (C β * X + C (β+α l)).natDegree ≤ 1 := by
    intro l
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · rw [natDegree_C]; exact Nat.zero_le _
  apply (sum_le_sum (fun l _ => e l)).trans
  simp

theorem eval_rate {β : ℂ} (hb : β ≠ 0) (α a : J → ℂ) (j : J) :
    (ratePoly β α a).eval (-(β+α j)/β) =
    a j * ∏ l ∈ univ.erase j, (α l-α j) := by
  have eq (l : J) : (C β * X + C (β+α l)).eval (-(β+α j)/β) = α l-α j := by
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C,mul_div_cancel₀ _ hb]
    ring
  unfold ratePoly
  rw [eval_finset_sum, sum_eq_single j]
  · simp only [eval_mul,eval_C,eval_prod,eq]
  · intro i _ hi
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ j⟩)
      (by rw [eq,sub_self]),mul_zero]
  · simp

theorem recover_rates [Nonempty J] (s : Finset I) (z : I → ℂ)
    (inj : Set.InjOn z (s : Set I)) (nz : ∀ i ∈ s, z i ≠ 0)
    {β : ℂ} (hb : β ≠ 0) (α : J → ℂ) (ha : Function.Injective α)
    (a b : I → J → ℂ)
    (same : ∀ n < s.card * Fintype.card J,
      ∑ i ∈ s, z i^(n+1) * (ratePoly β α (a i)).eval (n:ℂ) =
      ∑ i ∈ s, z i^(n+1) * (ratePoly β α (b i)).eval (n:ℂ)) :
    ∀ i ∈ s, a i = b i := by
  let p := fun (u : I → J → ℂ) (i : I) => C (z i) * ratePoly β α (u i)
  have bound (u : I → J → ℂ) (i : I) : (p u i).natDegree < Fintype.card J := by
    have card : 0 < Fintype.card J := Fintype.card_pos
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (rate_degree β α (u i))) (by omega)
  have eq := confluent_identification s z inj nz (p a) (p b) (Fintype.card J)
    (fun i _ => lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (bound a i) (bound b i))) (by
      intro n hn
      simpa only [p,eval_mul,eval_C,pow_succ,mul_assoc] using same n hn)
  intro i hi
  funext j
  have e := congrArg (Polynomial.eval (-(β+α j)/β)) (eq i hi)
  simp only [p,eval_mul,eval_C,eval_rate hb] at e
  have nn : (∏ l ∈ univ.erase j, (α l-α j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun l hl => sub_ne_zero.mpr (ha.ne (mem_erase.mp hl).1))
  exact mul_right_cancel₀ nn (mul_left_cancel₀ (nz i hi) e)
#print axioms rate_degree
#print axioms eval_rate
#print axioms recover_rates
end
end Sampling.Jets
end ProofsJets

/-! ## ComplexFlow -/
section ProofsComplexFlow
noncomputable section
/-! Exact identification of strongly continuous semigroups.
Time is the nonnegative real axis. No generator or bounded perturbation
principle is assumed. A reflection and a scalar flow on its fixed splitting
give the two necessary minimality conditions. -/

open scoped NNReal
namespace Sampling.ComplexFlow

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
abbrev Evolution (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  ℝ≥0 → X →L[ℂ] X

structure IsFlow (T : Evolution X) : Prop where
  init : ∀ x, T 0 x = x
  law : ∀ s t x, T (s+t) x = T s (T t x)
  orbit : ∀ x, Continuous (fun t => T t x)

def Identified (T : Evolution X) (C : X →L[ℂ] Y) (D : Set X) : Prop :=
  ∀ U : Evolution X, IsFlow U →
    (∀ t, ∀ d ∈ D, C (U t d) = C (T t d)) → U = T

/-- Totality via continuous complex linear functionals. -/
def TotalFamily (D : Set X) : Prop :=
  ∀ f : X →L[ℂ] ℂ, (∀ d ∈ D, f d = 0) → ∀ x, f x = 0

def Observable (T : Evolution X) (C : X →L[ℂ] Y) : Prop :=
  ∀ x, (∀ t, C (T t x) = 0) → x = 0

def orbitsOf (T : Evolution X) (D : Set X) : Set X :=
  {x | ∃ t, ∃ d ∈ D, T t d = x}

theorem total_ext {D : Set X} (ht : TotalFamily D) (F G : X →L[ℂ] Y)
    (he : ∀ d ∈ D, F d = G d) (x : X) : F x = G x := by
  by_contra hn
  have hy := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℂ (F x - G x) hy
  have h := ht (f.comp (F-G)) (by
    intro d hd
    simp [he d hd]) x
  change f (F x - G x) = 0 at h
  exact hy (Complex.ofReal_eq_zero.mp (hf.symm.trans h))
#print axioms total_ext

variable {T : Evolution X} {C : X →L[ℂ] Y} {D : Set X}

theorem intertwine (h : IsFlow T) (rig : Identified T C D)
    (S R : X →L[ℂ] X) (sr : ∀ x, S (R x) = x) (rs : ∀ x, R (S x) = x)
    (agree : ∀ t, ∀ d ∈ D, C (S (T t (R d))) = C (T t d)) :
    ∀ t x, S (T t x) = T t (S x) := by
  let U : Evolution X := fun t => S.comp ((T t).comp R)
  have hu : IsFlow U := by
    constructor
    · intro x
      change S (T 0 (R x)) = x
      rw [h.init, sr]
    · intro s t x
      change S (T (s+t) (R x)) = S (T s (R (S (T t (R x)))))
      rw [h.law, rs]
    · intro x
      exact S.continuous.comp (h.orbit (R x))
  have e := rig U hu agree
  intro t x
  have f := congrArg (fun V : Evolution X => V t (S x)) e
  change S (T t (R (S x))) = T t (S x) at f
  rwa [rs] at f
#print axioms intertwine

theorem blind_projection (h : IsFlow T) (rig : Identified T C D)
    (P : X →L[ℂ] X) (idem : ∀ x, P (P x) = P x)
    (blind : (∀ t, ∀ d ∈ D, P (T t d) = 0) ∨
      (∀ t x, C (T t (P x)) = 0)) : ∀ x, P x = 0 := by
  let S := ContinuousLinearMap.id ℂ X - (P + P)
  have hs (x : X) : S x = x - (P x + P x) := rfl
  have inv (x : X) : S (S x) = x := by
    rw [hs,hs,map_sub,map_add,idem]
    abel
  have hd : ∀ t, ∀ d ∈ D, C (T t (P d)) = 0 := by
    intro t d dd
    rcases blind with hl|hr
    · have e := hl 0 d dd
      rw [h.init] at e
      simp [e]
    · exact hr _ _
  have agree (t : ℝ≥0) (d : X) (dd : d ∈ D) : C (S (T t (S d))) = C (T t d) := by
    rcases blind with hl|hr
    · have e := hl 0 d dd
      rw [h.init] at e
      simp only [hs d, e, add_zero, sub_zero, hs, hl t d dd]
    · have hz (x : X) : C (P x) = 0 := by simpa only [h.init] using hr 0 x
      have hc (x : X) : C (S x) = C x := by rw [hs,map_sub,map_add,hz,add_zero,sub_zero]
      rw [hc,hs,map_sub,map_add,map_sub,map_add,hd t d dd,add_zero,sub_zero]
  have comm (t : ℝ≥0) (x : X) : P (T t x) = T t (P x) := by
    have z := intertwine h rig S S inv inv agree t x
    rw [hs, hs, map_sub, map_add] at z
    have u := sub_right_inj.mp z
    have u' : (2:ℂ) • P (T t x) = (2:ℂ) • T t (P x) := by
      rw [two_smul,two_smul,u]
    exact smul_right_injective X (by norm_num : (2:ℂ) ≠ 0) u'
  have unique (a : ℝ≥0 → ℂ) (ha : Continuous a) (az : a 0 = 1)
      (aa : ∀ s t, a (s+t) = a s * a t) (t : ℝ≥0) (x : X) :
      T t (x-P x) + a t • P x = T t x := by
    let V : Evolution X := fun s =>
      (T s).comp (ContinuousLinearMap.id ℂ X - P) + a s • P
    have hv (s : ℝ≥0) (v : X) : V s v = T s (v-P v) + a s • P v := rfl
    have proj (s : ℝ≥0) (v : X) : P (V s v) = a s • P v := by
      rw [hv,map_add,comm,map_sub,idem,sub_self,map_zero,zero_add,map_smul,idem]
    have flow : IsFlow V := by
      constructor
      · intro v
        rw [hv,h.init,az,one_smul,sub_add_cancel]
      · intro s r v
        rw [hv,hv s,proj,hv r,add_sub_cancel_right,h.law,aa,mul_smul]
      · intro v
        exact (h.orbit (v-P v)).add (ha.smul continuous_const)
    have same (s : ℝ≥0) (d : X) (dd : d ∈ D) : C (V s d) = C (T s d) := by
      have hz := hd 0 d dd
      rw [h.init] at hz
      rw [hv,map_add,map_smul,hz,smul_zero,add_zero,map_sub,map_sub,hd s d dd,sub_zero]
    have ve := rig V flow same
    rw [← hv,ve]
  intro x
  have h1 := unique (fun _ => 1) continuous_const rfl (by simp) 1 x
  have h2 := unique (fun s => (Real.exp (s : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe))
    (by simp) (fun s t => by simp only [NNReal.coe_add,Real.exp_add,Complex.ofReal_mul]) 1 x
  have eq := add_left_cancel (h2.trans h1.symm)
  have hz : ((Real.exp 1 : ℂ) - 1) • P x = 0 := by
    rw [sub_smul,sub_eq_zero]
    simpa only [NNReal.coe_one] using eq
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one))))
#print axioms blind_projection
end Sampling.ComplexFlow

namespace Sampling.ComplexFlow
open scoped NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {T : Evolution X} {C : X →L[ℂ] Y} {D : Set X}

theorem hidden_coordinate (h : IsFlow T) (rig : Identified T C D)
    (obs : Observable T C) (f : X →L[ℂ] ℂ) (hd : ∀ d ∈ D, f d = 0)
    (y : X) (hy : C y = 0) (hn : y ≠ 0) : ∀ x, f x = 0 := by
  obtain ⟨a,b,ha,he⟩ : ∃ a b : ℂ, a ≠ 0 ∧ b + a * (1 + b * f y) = 0 := by
    by_cases h0 : f y = 0
    · exact ⟨1,-1,one_ne_zero,by simp [h0]⟩
    · refine ⟨-2 / f y,-2 / f y,div_ne_zero (by norm_num) h0, ?_⟩
      rw [div_mul_cancel₀ _ h0]
      ring
  let S := fun r : ℂ => ContinuousLinearMap.id ℂ X + r • f.smulRight y
  have evalS (r : ℂ) (x : X) : S r x = x + r • (f x • y) := rfl
  have inv (r s : ℂ) (e : s + r * (1 + s * f y) = 0) (x : X) :
      S r (S s x) = x := by
    rw [evalS, evalS, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_smul, smul_smul, add_assoc, ← add_smul]
    rw [show s * f x + r * (f x + s * (f x * f y)) =
          (s + r * (1 + s * f y)) * f x by ring, e, zero_mul, zero_smul, add_zero]
  have hc (x : X) : C (S a x) = C x := by
    rw [evalS, map_add, map_smul, map_smul, hy, smul_zero, smul_zero, add_zero]
  have eq := intertwine h rig (S a) (S b) (inv a b he) (inv b a (by rw [show a + b * (1 + a * f y) = b + a * (1 + b * f y) by ring, he])) (by
    intro t d dd
    rw [hc, evalS, hd d dd, zero_smul, smul_zero, add_zero])
  intro x
  have same : S a x - x = 0 := by
    apply obs
    intro t
    rw [map_sub, ← eq, map_sub, hc, sub_self]
  rw [evalS, add_sub_cancel_left] at same
  exact (smul_eq_zero.mp ((smul_eq_zero.mp same).resolve_left ha)).resolve_right hn
#print axioms hidden_coordinate

/-- Full criterion for a known family of starting states. -/
theorem identification_iff (h : IsFlow T) (C : X →L[ℂ] Y) (D : Set X) :
    Identified T C D ↔ TotalFamily (orbitsOf T D) ∧ Observable T C ∧
      (TotalFamily D ∨ Function.Injective C) := by
  constructor
  · intro rig
    have reach : TotalFamily (orbitsOf T D) := by
      intro f hf x
      by_contra hn
      let y := (f x)⁻¹ • x
      have hy : f y = 1 := by
        unfold y
        rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
      let P := f.smulRight y
      have hp (z : X) : P z = f z • y := rfl
      have hproj (z : X) : P (P z) = P z := by
        rw [hp,hp,map_smul,hy,smul_eq_mul,mul_one]
      have blind (t : ℝ≥0) (d : X) (hd : d ∈ D) : P (T t d) = 0 := by
        rw [hp, hf _ ⟨t,d,hd,rfl⟩,zero_smul]
      have z := blind_projection h rig P hproj (.inl blind) y
      rw [hp,hy,one_smul] at z
      rw [z, map_zero] at hy
      exact zero_ne_one hy
    have obs : Observable T C := by
      intro x hx
      by_contra hn
      obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hn)
      let f : X →L[ℂ] ℂ := (‖x‖:ℂ)⁻¹ • g
      have hf : f x = 1 := by
        change (‖x‖:ℂ)⁻¹ * g x = 1
        rw [hg]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
      let P := f.smulRight x
      have hp (z : X) : P z = f z • x := rfl
      have hproj (z : X) : P (P z) = P z := by
        rw [hp,hp,map_smul,hf,smul_eq_mul,mul_one]
      have blind (t : ℝ≥0) (z : X) : C (T t (P z)) = 0 := by
        rw [hp,map_smul,map_smul,hx,smul_zero]
      have z := blind_projection h rig P hproj (.inr blind) x
      rw [hp,hf,one_smul] at z
      exact hn z
    refine ⟨reach,obs,?_⟩
    by_cases inj : Function.Injective C
    · exact .inr inj
    · have bad : ∃ x y, C x = C y ∧ x ≠ y := by
        by_contra hn
        exact inj (fun x y he => Classical.byContradiction (fun hne => hn ⟨x,y,he,hne⟩))
      obtain ⟨x,y,he,hne⟩ := bad
      exact .inl (fun f hf => hidden_coordinate h rig obs f hf (x-y)
        (by rw [map_sub,he,sub_self]) (sub_ne_zero.mpr hne))
  · rintro ⟨reach,obs,which⟩ U u agree
    rcases which with total|inj
    · have allEq (t : ℝ≥0) (x : X) : C (U t x) = C (T t x) :=
        total_ext total (C.comp (U t)) (C.comp (T t)) (agree t) x
      funext t
      apply ContinuousLinearMap.ext
      intro x
      apply sub_eq_zero.mp
      apply obs
      intro s
      rw [map_sub,map_sub, ← allEq s (U t x), ← u.law, ← h.law, allEq, sub_self]
    · have same (t : ℝ≥0) (d : X) (dd : d ∈ D) : U t d = T t d := inj (agree t d dd)
      funext s
      apply ContinuousLinearMap.ext
      apply total_ext reach
      rintro _ ⟨t,d,dd,rfl⟩
      rw [← same t d dd, ← u.law, same (s+t) d dd, h.law, same t d dd]
#print axioms identification_iff

theorem dense_time_iff (h : IsFlow T) (C : X →L[ℂ] Y) (D : Set X)
    (A : Set ℝ≥0) (denseA : Dense A) :
    (∀ U : Evolution X, IsFlow U →
      (∀ t ∈ A, ∀ d ∈ D, C (U t d) = C (T t d)) → U = T) ↔
    TotalFamily (orbitsOf T D) ∧ Observable T C ∧ (TotalFamily D ∨ Function.Injective C) := by
  rw [← identification_iff h C D]
  constructor
  · exact fun hd U u he => hd U u (fun t _ => he t)
  · intro hi U u he
    apply hi U u
    intro t d dd
    exact congrFun (Continuous.ext_on denseA (C.continuous.comp (u.orbit d))
      (C.continuous.comp (h.orbit d)) (fun s hs => he s hs d dd)) t
#print axioms dense_time_iff
end Sampling.ComplexFlow
end
end ProofsComplexFlow

/-! ## Generator -/
section ProofsGenerator
namespace Sampling.ComplexFlow
open Set Filter Topology
open scoped NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem total_dense (D : Set X) :
    TotalFamily D ↔ Dense (Submodule.span ℂ D : Set X) := by
  let M := (Submodule.span ℂ D).topologicalClosure
  constructor
  · intro total x
    letI : IsClosed (M : Set X) := (Submodule.span ℂ D).isClosed_topologicalClosure
    let q : X →L[ℂ] (X ⧸ M) := M.mkQ.mkContinuous 1 (fun x => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le M x)
    have hq (x : X) : q x = 0 ↔ x ∈ M := Submodule.Quotient.mk_eq_zero M
    change x ∈ M
    apply (hq x).mp
    by_contra hn
    obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ (q x) (norm_ne_zero_iff.mpr hn)
    have e := total (f.comp q) (fun d hd => by
      rw [ContinuousLinearMap.comp_apply,(hq d).mpr
        ((Submodule.span ℂ D).le_topologicalClosure (Submodule.subset_span hd)),map_zero]) x
    exact (norm_ne_zero_iff.mpr hn) (Complex.ofReal_eq_zero.mp (hf.symm.trans e))
  · intro hd f h x
    have le : Submodule.span ℂ D ≤ f.ker :=
      Submodule.span_le.mpr (fun y hy => h y hy)
    exact closure_minimal le f.isClosed_ker (hd x)

def graphOn (U : Evolution X) (A : Set ℝ≥0) : Set (X × X) :=
  {w | Tendsto (fun t : ℝ≥0 => ((t:ℝ):ℂ)⁻¹ • (U t w.1-w.1))
    (𝓝[Ioi 0 ∩ A] 0) (𝓝 w.2)}

/-- Derivatives can be read on dense positive times, without assuming
the state in advance to lie in the domain of the generator. -/
theorem graph_dense {T : Evolution X} (h : IsFlow T) (A : Set ℝ≥0) (ha : Dense A) :
    graphOn T A = graphOn T Set.univ := by
  ext w
  let f := fun t : ℝ≥0 => ((t:ℝ):ℂ)⁻¹ • (T t w.1-w.1)
  change Tendsto f (𝓝[Ioi 0 ∩ A] 0) (𝓝 w.2) ↔
    Tendsto f (𝓝[Ioi 0 ∩ Set.univ] 0) (𝓝 w.2)
  rw [inter_univ]
  refine ⟨?_,fun l => l.mono_left (nhdsWithin_mono _ inter_subset_left)⟩
  intro l
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (Metric.tendsto_nhds.mp l (ε/2) (half_pos he))
  obtain ⟨O,ov,op,oz⟩ := mem_nhds_iff.mp hV
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨O,op.mem_nhds oz,?_⟩
  rintro t ⟨to',tp⟩
  change dist (f t) w.2 < ε
  have pos : 0 < t := tp
  have ct : ContinuousAt f t := by
    have ne : ((t:ℝ):ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    exact ((Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.inv₀ ne).smul
      ((h.orbit w.1).continuousAt.sub continuousAt_const)
  by_contra! bad
  have near : ∀ᶠ s in 𝓝 t, ε/2 < dist (f s) w.2 :=
    (ct.dist continuousAt_const).eventually (lt_mem_nhds ((half_lt_self he).trans_le bad))
  have hit := mem_closure_iff_nhds.mp (ha t) _
    (inter_mem (inter_mem (op.mem_nhds to') (isOpen_Ioi.mem_nhds tp)) near)
  obtain ⟨s,⟨⟨so,sp⟩,far⟩,sa⟩ := hit
  have e1 : ε/2 < dist (f s) w.2 := far
  have e2 : dist (f s) w.2 < ε/2 := hsub ⟨ov so,sp,sa⟩
  exact e1.not_ge e2.le

/-- Simultaneous determination of the flow and full generator graph
from calibrated data, stated using the actual closures of spans. -/
theorem calibrated_iff {T : Evolution X} (h : IsFlow T)
    (C : X →L[ℂ] Y) (D : Set X) (A : Set ℝ≥0) (ha : Dense A) :
    (∀ U : Evolution X, IsFlow U →
      (∀ t ∈ A, ∀ d ∈ D, C (U t d) = C (T t d)) →
        U = T ∧ graphOn U A = graphOn T Set.univ) ↔
    Dense (Submodule.span ℂ (orbitsOf T D) : Set X) ∧
    (∀ x, (∀ t, C (T t x) = 0) → x = 0) ∧
    (Dense (Submodule.span ℂ D : Set X) ∨ Function.Injective C) := by
  rw [← total_dense,← total_dense]
  change _ ↔ TotalFamily (orbitsOf T D) ∧ Observable T C ∧ (TotalFamily D ∨ Function.Injective C)
  rw [← dense_time_iff h C D A ha]
  constructor
  · exact fun f U u d => (f U u d).1
  intro f U u d
  have eq := f U u d
  exact ⟨eq,by rw [eq,graph_dense h A ha]⟩
#print axioms total_dense
#print axioms graph_dense
#print axioms calibrated_iff
end Sampling.ComplexFlow
end ProofsGenerator

/-! ## Visible -/
section ProofsVisible
/-! Altered minimal polynomials of arbitrary, possibly defective endomorphisms.
The construction includes the zero output, singular operators and invisible modes. -/
namespace Sampling
open Polynomial Module Finset Submodule.IsPrincipal
noncomputable section
variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ H) (C : H →ₗ[ℂ] V)

def blindIdeal (D : Set H) : Ideal ℂ[X] where
  carrier := {p | ∀ x ∈ D, ∀ q : ℂ[X], C (aeval A q (aeval A p x)) = 0}
  zero_mem' := by intro x _ q; simp
  add_mem' := by
    intro p r hp hr x hx q
    rw [map_add,LinearMap.add_apply,map_add,map_add,hp x hx q,hr x hx q,add_zero]
  smul_mem' := by
    intro r p h x hx q
    change C (aeval A q (aeval A (r*p) x)) = 0
    simpa only [map_mul, Module.End.mul_apply] using h x hx (q*r)

def visiblePoly (D : Set H) : ℂ[X] := normalize (generator (blindIdeal A C D))

theorem visible_dvd_iff (D : Set H) (p : ℂ[X]) :
    visiblePoly A C D ∣ p ↔ ∀ x ∈ D, ∀ q : ℂ[X], C (aeval A q (aeval A p x)) = 0 := by
  unfold visiblePoly
  rw [normalize_dvd_iff, ← mem_iff_generator_dvd]
  rfl

theorem sensor_dvd_iff (p : ℂ[X]) :
    visiblePoly A C Set.univ ∣ p ↔ ∀ x, C (aeval A p x) = 0 := by
  rw [visible_dvd_iff]
  constructor
  · intro h x
    simpa only [map_one, Module.End.one_apply] using h x (Set.mem_univ x) 1
  · intro h x _ q
    have eq : aeval A q (aeval A p x) = aeval A p (aeval A q x) := by
      rw [← Module.End.mul_apply,← map_mul,mul_comm, map_mul,Module.End.mul_apply]
    rw [eq,h]

variable [fd : FiniteDimensional ℂ H]
include fd

theorem altered_chain (D : Set H) :
    visiblePoly A C D ∣ visiblePoly A C Set.univ ∧
      visiblePoly A C Set.univ ∣ minpoly ℂ A ∧ minpoly ℂ A ∣ A.charpoly := by
  refine ⟨(visible_dvd_iff A C D _).mpr (fun x _ =>
    (visible_dvd_iff A C Set.univ _).mp (dvd_refl _) x (Set.mem_univ _)),?_,
    A.minpoly_dvd_charpoly⟩
  rw [sensor_dvd_iff]
  intro x
  simp [minpoly.aeval]

theorem visible_size (D : Set H) :
    (visiblePoly A C D).Monic ∧ (visiblePoly A C D).natDegree ≤ finrank ℂ H := by
  obtain ⟨a,b,c⟩ := altered_chain A C D
  have d := (a.trans b).trans c
  have n := A.charpoly_monic.ne_zero
  constructor
  · apply monic_normalize
    intro e
    unfold visiblePoly at d
    rw [e,normalize_zero,zero_dvd_iff] at d
    exact n d
  · simpa only [A.charpoly_natDegree] using natDegree_le_of_dvd d n

/-- Cayley-Hamilton turns the entire quantified orbit condition into a finite sum. -/
theorem krylov_test {r : ℕ} (hr : finrank ℂ H ≤ r) (x : H) :
    (∀ q : ℂ[X], C (aeval A q x) = 0) ↔ ∀ n < r, C ((A^n) x) = 0 := by
  constructor
  · intro h n _
    simpa only [map_pow, aeval_X] using h (X^n)
  intro h q
  rw [A.aeval_eq_aeval_mod_charpoly]
  by_cases he : q %ₘ A.charpoly = 0
  · simp [he]
  have lt := natDegree_lt_natDegree he (degree_modByMonic_lt q A.charpoly_monic)
  rw [A.charpoly_natDegree] at lt
  rw [aeval_eq_sum_range' (lt.trans_le hr) A, LinearMap.sum_apply,map_sum]
  exact sum_eq_zero fun i hi => by
    rw [LinearMap.smul_apply,map_smul,h i (mem_range.mp hi),smul_zero]

/-- Direct divisibility test from the actual first 2r vector samples. -/
theorem altered_samples {r : ℕ} (hr : finrank ℂ H ≤ r) (x : H) (p : ℂ[X])
    (hp : p.natDegree ≤ r) :
    visiblePoly A C {x} ∣ p ↔ ∀ n < r,
      ∑ i ∈ range (r+1), p.coeff i • C ((A^(n+i)) x) = 0 := by
  rw [visible_dvd_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [krylov_test A C hr]
  simp only [aeval_eq_sum_range' (Nat.lt_succ_of_le hp) A,LinearMap.sum_apply,map_sum,
    LinearMap.smul_apply,map_smul,pow_add,Module.End.mul_apply]
#print axioms visible_dvd_iff
#print axioms sensor_dvd_iff
#print axioms altered_chain
#print axioms visible_size
#print axioms krylov_test
#print axioms altered_samples
end
end Sampling



namespace Sampling
open Polynomial Module Finset
noncomputable section

/-- Strip a primary factor from a known annihilator instead of computing
any Jordan basis. This works also when the chosen point is not a root. -/
theorem strip_primary {p r q : ℂ[X]} (z : ℂ) (h : p ∣ r) (hn : r ≠ 0)
    (hr : r = q * (X - C z)^r.rootMultiplicity z) (k : ℕ) :
    p ∣ q * (X - C z)^k ↔ p.rootMultiplicity z ≤ k := by
  obtain ⟨d,hd⟩ := h
  have nd : d ≠ 0 := right_ne_zero_of_mul (hd ▸ hn : p*d ≠ 0)
  have nq : q ≠ 0 := left_ne_zero_of_mul (show q * (X-C z)^r.rootMultiplicity z ≠ 0 from
    fun e => hn (hr.trans e))
  have hm : r.rootMultiplicity z = p.rootMultiplicity z + d.rootMultiplicity z := by
    rw [hd, rootMultiplicity_mul (by rwa [← hd])]
  have nt := mul_ne_zero nd (pow_ne_zero k (X_sub_C_ne_zero z))
  calc
    _ ↔ p*d ∣ (q * (X-C z)^k)*d := (mul_dvd_mul_iff_right nd).symm
    _ ↔ (X-C z)^r.rootMultiplicity z ∣ d*(X-C z)^k := by
      rw [← hd]
      conv => lhs; lhs; rw [hr]
      rw [mul_assoc, mul_comm ((X-C z)^k),mul_dvd_mul_iff_left nq]
    _ ↔ _ := by
      rw [← le_rootMultiplicity_iff nt, rootMultiplicity_mul_X_sub_C_pow nd,hm]
      omega

variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ H] (A : Module.End ℂ H) (C : H →ₗ[ℂ] V)

/-- The visible order equals the first vanishing level of a primary
Krylov test for an arbitrary probe family. -/
theorem primary_level (D : Set H) (z : ℂ) {q : ℂ[X]}
    (hr : A.charpoly = q * (X - Polynomial.C z)^A.charpoly.rootMultiplicity z) (k : ℕ) :
    (visiblePoly A C D).rootMultiplicity z ≤ k ↔
    ∀ x ∈ D, ∀ n < finrank ℂ H,
      C ((A^n) (aeval A (q * (X - Polynomial.C z)^k) x)) = 0 := by
  obtain ⟨a,b,c⟩ := altered_chain A C D
  rw [← strip_primary z ((a.trans b).trans c) A.charpoly_monic.ne_zero hr k,visible_dvd_iff]
  exact forall_congr' fun x => forall_congr' fun _ => krylov_test A C le_rfl _

/-- Equality of the measured prefix implies equality of the normalized
polynomials even across different state spaces and state dimensions. -/
theorem identified_polynomial {J : Type*} [AddCommGroup J] [Module ℂ J]
    [FiniteDimensional ℂ J] (F : Module.End ℂ J) (G : J →ₗ[ℂ] V)
    (x : H) (v : J) {r : ℕ} (ha : finrank ℂ H ≤ r) (hf : finrank ℂ J ≤ r)
    (same : ∀ n < 2*r, C ((A^n) x) = G ((F^n) v)) :
    visiblePoly A C {x} = visiblePoly F G {v} := by
  have eq (p : ℂ[X]) (hp : p.natDegree ≤ r) :
      visiblePoly A C {x} ∣ p ↔ visiblePoly F G {v} ∣ p := by
    rw [altered_samples A C ha x p hp,altered_samples F G hf v p hp]
    refine forall_congr' fun n => forall_congr' fun hn => ?_
    have h (i : ℕ) (hi : i ∈ range (r+1)) : C ((A^(n+i)) x) = G ((F^(n+i)) v) := by
      rw [mem_range] at hi
      exact same _ (by omega)
    rw [sum_congr (s₁ := range (r+1)) (s₂ := range (r+1)) rfl
      (fun i hi => congrArg (fun w : V => p.coeff i • w) (h i hi))]
  obtain ⟨p,hp⟩ := visible_size A C {x}
  obtain ⟨q,hq⟩ := visible_size F G {v}
  have d := (eq _ (hq.trans hf)).mpr (dvd_refl _)
  have e := (eq _ (hp.trans ha)).mp (dvd_refl _)
  exact eq_of_dvd_of_natDegree_le_of_leadingCoeff d (natDegree_le_of_dvd e p.ne_zero)
    (p.leadingCoeff.trans q.leadingCoeff.symm)
#print axioms strip_primary
#print axioms primary_level
#print axioms identified_polynomial
end
end Sampling
end ProofsVisible

/-! ## Grid -/
section ProofsGrid
/-! Mixed-clock uniqueness without simultaneous triangularization. -/
namespace Sampling
open Module Set
section Grid
variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem finite_grid_zero (T : ℝ → Module.End ℂ H) (C : H →ₗ[ℂ] V)
    (start : ∀ x, T 0 x = x) (law : ∀ t s x, T (t+s) x = T t (T s x))
    (x : H) (ct : Continuous (fun t => C (T t x)))
    {h k : ℝ} (irr : Irrational (h/k)) {r : ℕ} (hr : finrank ℂ H ≤ r)
    (small : ∀ n < r, ∀ m < r, C (T ((n:ℝ)*h+(m:ℝ)*k) x) = 0) :
    ∀ t, C (T t x) = 0 := by
  have step (a : ℝ) (n : ℕ) (v : H) : (T a ^ n) v = T ((n:ℝ)*a) v := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,Nat.cast_succ,add_mul,one_mul,add_comm,law]
  have extend (a : ℝ) (v : H) (B : H →ₗ[ℂ] V)
      (low : ∀ n < r, B (T ((n:ℝ)*a) v) = 0) (n : ℕ) : B (T ((n:ℝ)*a) v) = 0 := by
    have z := (krylov_test (T a) B hr v).mpr (by
      intro i hi
      rw [step]
      exact low i hi)
    simpa only [map_pow,Polynomial.aeval_X, step] using z (Polynomial.X^n)
  let W : Submodule ℂ H := {
    carrier := {v | ∀ n m : ℕ, C (T ((n:ℝ)*h+(m:ℝ)*k) v) = 0}
    zero_mem' := by intro n m; simp
    add_mem' := by
      intro u v hu hv n m
      rw [map_add,map_add,hu n m,hv n m,add_zero]
    smul_mem' := by
      intro c v hv n m
      rw [map_smul,map_smul,hv n m,smul_zero]
    }
  have wx : x ∈ W := by
    intro n m
    rw [law]
    apply extend h (T (m*k) x) C _ n
    intro i hi
    apply extend k x (C.comp (T (i*h))) _ m
    intro j hj
    rw [LinearMap.comp_apply,← law]
    exact small i hi j hj
  let G : AddSubgroup ℝ := {
    carrier := {t | ∀ v ∈ W, T t v ∈ W}
    zero_mem' := by intro v hv; rwa [start]
    add_mem' := by
      intro a b ha hb v hv
      rw [law]
      exact ha _ (hb v hv)
    neg_mem' := by
      intro a ha v hv
      let F : W →ₗ[ℂ] W := (T a).restrict ha
      have inj : Function.Injective F := by
        intro u w hu
        have he : T a u = T a w := congrArg Subtype.val hu
        have eq := congrArg (T (-a)) he
        rw [← law,← law,neg_add_cancel,start,start] at eq
        exact Subtype.ext eq
      obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp inj) (⟨v,hv⟩ : W)
      have he : T a u = v := congrArg Subtype.val hu
      rw [← he,← law,neg_add_cancel,start]
      exact u.property
    }
  have pair : ({h,k} : Set ℝ) ⊆ G := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with ht|ht
    · subst t
      intro v hv n m
      rw [← law, show n*h + m*k + h = ((↑(n+1:ℕ)):ℝ)*h + m*k by push_cast; ring]
      exact hv _ _
    · have hk : t = k := ht
      subst t
      intro v hv n m
      rw [← law, show n*h + m*k + k = n*h + ((↑(m+1:ℕ)):ℝ)*k by push_cast; ring]
      exact hv _ _
  have den : Dense (G : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr irr).mono ((AddSubgroup.closure_le G).mpr pair)
  have zero (t : ℝ) (ht : t ∈ (G : Set ℝ)) : C (T t x) = 0 := by
    have h0 := ht x wx 0 0
    simpa [start] using h0
  exact fun t => congrFun (Continuous.ext_on den ct (show Continuous (fun _ : ℝ => (0:V)) from continuous_const) zero) t
#print axioms finite_grid_zero
end Grid
end Sampling
end ProofsGrid

/-! ## Mix -/
section ProofsMix
namespace Sampling
noncomputable section
open Module NormedSpace
variable {H J V : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedSpace ℝ J] [IsScalarTower ℝ ℂ J]
  [FiniteDimensional ℂ J] [CompleteSpace J]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

def clockOp (A : H →L[ℂ] H) (t : ℝ) : Module.End ℂ H :=
  (exp (t • A)).toLinearMap

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem clock_zero (A : H →L[ℂ] H) (x : H) : clockOp A 0 x = x := by
  unfold clockOp
  rw [zero_smul,exp_zero]
  rfl

omit [FiniteDimensional ℂ H] in
theorem clock_add (A : H →L[ℂ] H) (s t : ℝ) (x : H) :
    clockOp A (s+t) x = clockOp A s (clockOp A t x) := by
  have hc : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  unfold clockOp
  rw [add_smul,exp_add_of_commute_of_mem_ball hc
    ((expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)]
  rfl

omit [FiniteDimensional ℂ H] in
theorem clock_deriv (A : H →L[ℂ] H) (C : H →L[ℂ] V) (x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => C (clockOp A s x)) (C (clockOp A t (A x))) t := by
  let P : (H →L[ℂ] H) →L[ℂ] V := C.comp (ContinuousLinearMap.apply ℂ H x)
  have h := (P.hasFDerivAt.comp_hasDerivAt (t:ℂ)
    (hasDerivAt_exp_smul_const A (t:ℂ))).scomp t Complex.ofRealCLM.hasDerivAt
  have e (s : ℝ) : (s:ℂ) • A = s • A := by
    ext y
    change (s:ℂ) • (A y) = s • (A y)
    exact IsScalarTower.algebraMap_smul ℂ s (A y)
  simp only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,one_smul,e] at h
  exact h

/-- End-to-end spectral uniqueness on a mixed grid, allowing unequal
dimensions and unknown coordinates. All generator Jordan orders are those
of the trajectory polynomial. -/
theorem mixed_clocks (A : H →L[ℂ] H) (B : J →L[ℂ] J)
    (C : H →L[ℂ] V) (D : J →L[ℂ] V) (x : H) (v : J)
    {h k : ℝ} (irr : Irrational (h/k)) {r : ℕ}
    (ha : finrank ℂ H ≤ r) (hb : finrank ℂ J ≤ r)
    (data : ∀ n < 2*r, ∀ m < 2*r, C (exp (((n:ℝ)*h+(m:ℝ)*k) • A) x) =
      D (exp (((n:ℝ)*h+(m:ℝ)*k) • B) v)) :
    (∀ t : ℝ, C (exp (t • A) x) = D (exp (t • B) v)) ∧
    visiblePoly A.toLinearMap C.toLinearMap {x} =
      visiblePoly B.toLinearMap D.toLinearMap {v} := by
  let T := fun t => (clockOp A t).prodMap (clockOp B t)
  let P := C.toLinearMap.coprod (-D.toLinearMap)
  have hf (t : ℝ) : P (T t (x,v)) = C (clockOp A t x) - D (clockOp B t v) := by
    rw [sub_eq_add_neg]
    rfl
  have ct : Continuous (fun t => P (T t (x,v))) := by
    simp_rw [hf]
    exact continuous_iff_continuousAt.mpr fun t =>
      (clock_deriv A C x t).continuousAt.sub (clock_deriv B D v t).continuousAt
  have zero : ∀ t, P (T t (x,v)) = 0 := by
    apply finite_grid_zero T P _ _ (x,v) ct irr (show finrank ℂ (H × J) ≤ 2*r by
      rw [finrank_prod]; omega)
    · intro n hn m hm
      rw [hf]
      exact sub_eq_zero.mpr (data n hn m hm)
    · intro y
      exact Prod.ext (clock_zero A y.1) (clock_zero B y.2)
    · intro t s y
      exact Prod.ext (clock_add A t s y.1) (clock_add B t s y.2)
  have same (t : ℝ) : C (clockOp A t x) = D (clockOp B t v) := by
    apply sub_eq_zero.mp
    rw [← hf,zero]
  refine ⟨same,identified_polynomial A.toLinearMap C.toLinearMap B.toLinearMap D.toLinearMap
    x v ha hb ?_⟩
  have derivatives (n : ℕ) : ∀ t, C (clockOp A t ((A.toLinearMap ^ n) x)) =
      D (clockOp B t ((B.toLinearMap ^ n) v)) := by
    induction n with
    | zero => exact same
    | succ n ih =>
      intro t
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      have d := clock_deriv A C ((A.toLinearMap ^ n) x) t
      rw [funext ih] at d
      exact d.unique (clock_deriv B D ((B.toLinearMap ^ n) v) t)
  intro n _
  simpa only [clock_zero] using derivatives n 0
#print axioms clock_zero
#print axioms clock_add
#print axioms clock_deriv
#print axioms mixed_clocks
end
end Sampling
end ProofsMix

/-! ## Tonelli -/
section ExtensionTonelli
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace Sampling
noncomputable section
variable {I X : Type*} [Countable I] [NormedAddCommGroup X]

def IntegralFrame (f : I → ℝ → X → ℝ) (T : ℝ) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ x,
    ENNReal.ofReal (a * ‖x‖^2) ≤
      ∫⁻ t in Ioc 0 T, ∑' i, ENNReal.ofReal (f i t x) ∧
    (∫⁻ t in Ioc 0 T, ∑' i, ENNReal.ofReal (f i t x)) ≤ ENNReal.ofReal (B * ‖x‖^2)

theorem integral_frame_iff {T : ℝ} (ht : 0 < T) (f : I → ℝ → X → ℝ)
    (hf : ∀ i t x, 0 ≤ f i t x)
    (hi : ∀ i x, IntervalIntegrable (fun t => f i t x) volume 0 T) :
    IntegralFrame f T ↔ SumFrame (fun i x => ∫ t in (0:ℝ)..T, f i t x) := by
  let q := fun i x => ∫ t in (0:ℝ)..T, f i t x
  have pos (i : I) (x : X) : 0 ≤ q i x :=
    intervalIntegral.integral_nonneg ht.le (fun t _ => hf i t x)
  have h (i : I) (x : X) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hi i x)
  have eq (x : X) :
      (∫⁻ t in Ioc 0 T, ∑' i, ENNReal.ofReal (f i t x)) = ∑' i, ENNReal.ofReal (q i x) := by
    rw [lintegral_tsum (fun i => (h i x).aemeasurable.ennreal_ofReal)]
    apply tsum_congr
    intro i
    unfold q
    rw [intervalIntegral.integral_of_le ht.le,
        ofReal_integral_eq_lintegral_ofReal (h i x) (Filter.Eventually.of_forall fun t => hf i t x)]
  constructor
  · rintro ⟨a,B,ha,hB,hf'⟩
    refine ⟨a,B,ha,hB,fun x => ?_⟩
    obtain ⟨lo,up⟩ := hf' x
    rw [eq x] at lo up
    have sm : Summable (fun i => q i x) := by
      have b := ENNReal.summable_toReal (ne_of_lt (up.trans_lt ENNReal.ofReal_lt_top))
      simpa only [ENNReal.toReal_ofReal (pos _ x)] using b
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pos i x) sm] at lo up
    exact ⟨sm,(ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i => pos i x)).mp lo,
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp up⟩
  rintro ⟨a,B,ha,hB,g⟩
  refine ⟨a,B,ha,hB,fun x => ?_⟩
  rw [eq,← ENNReal.ofReal_tsum_of_nonneg (fun i => pos i x) (g x).1]
  exact ⟨ENNReal.ofReal_le_ofReal (g x).2.1,ENNReal.ofReal_le_ofReal (g x).2.2⟩

variable {S E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    [NormedAlgebra ℚ E]
    {ev : S → E →ₐ[ℂ] ℂ} {l : S → ℂ} {U : ℂ → E} {M : ℝ}
    [InnerProductSpace ℂ X] [CompleteSpace X]

theorem measured_spectral_window (h : PowerModel ev l U M) (R : E →L[ℝ] Operator X)
    (mult : ∀ a b x, R (a*b) x = R b (R a x))
    (V : ℝ → X →L[ℂ] X) (start : ∀ x, V 0 x = x)
    (rep : ∀ t : ℝ, 0 < t → (ContinuousLinearMap.adjoint (V t)).restrictScalars ℝ = R (U (t:ℂ)))
    (g : I → X) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hl : 0 < L) : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) L := by
  let W := fun t => (ContinuousLinearMap.adjoint (V t)).restrictScalars ℝ
  let C := fun i => (innerSL ℂ (g i)).restrictScalars ℝ
  have init : ∀ x, W 0 x = x := by
    have st : V 0 = ContinuousLinearMap.id ℂ X := ContinuousLinearMap.ext start
    intro x
    simp [W,st]
  have an : AnalyticOnNhd ℝ W (Ioi 0) := by
    intro t ht'
    have ha : AnalyticAt ℝ U (t:ℂ) := h.holomorphic ht' |>.restrictScalars
    have hb : AnalyticAt ℝ (fun r : ℝ => R (U (r:ℂ))) t :=
      (R.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt t))
    exact hb.congr ((eventually_gt_nhds ht').mono fun r hr => (rep r hr).symm)

  have eq (s : ℝ) (hs : 0 < s) :
      IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) s ↔
        SumFrame (fun i x => ∫ t in (0:ℝ)..s, ‖C i (W t x)‖^2) := by
    have sc (i : I) (t : ℝ) (x : X) : ‖⟪x,V t (g i)⟫_ℂ‖ = ‖C i (W t x)‖ := by
      change _ = ‖⟪g i, ContinuousLinearMap.adjoint (V t) x⟫_ℂ‖
      rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    simp_rw [sc]
    apply integral_frame_iff hs _ (fun _ _ _ => sq_nonneg _)
    intro i x
    let a : ℝ := 0
    let b : ℝ := s
    have ha : 0 ≤ a := le_rfl
    have hab : a ≤ b := hs.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have ct : ContinuousOn (fun t => ‖C i (W t x)‖^2) (Ioc a b) := by
      intro t ht'
      have ct := (an t (ha.trans_lt ht'.1)).continuousAt
      exact (((C i).continuous.continuousAt.comp (ct.clm_apply continuousAt_const)).norm.pow 2).continuousWithinAt
    let K := (‖C i‖ * ((‖R‖ * Real.exp (b*M))*‖x‖))^2
    have major : IntegrableOn (fun _ => K) (Ioc a b) volume := integrableOn_const
      (measure_Ioc_lt_top.ne)
    apply Integrable.mono' major (ct.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
    have tp : 0 < t := ha.trans_lt ht'.1
    have bd : ‖U (t:ℂ)‖ ≤ Real.exp (b*M) := by
      apply h.norming _ _ (Real.exp_pos _).le
      intro j
      rw [h.law _ (by simpa using tp),Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact (mul_le_mul_of_nonneg_left (h.above j) tp.le).trans
        (mul_le_mul_of_nonneg_right ht'.2 h.pos)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _), show W t = _ from rep t tp]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((C i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((R (U (t:ℂ))).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _)))
        (norm_nonneg _))) (norm_nonneg _))
  exact (eq L hl).mpr (spectral_window h R mult W init rep C ht ((eq T ht).mp frame) L hl)
#print axioms integral_frame_iff
#print axioms measured_spectral_window
end
end Sampling
end ExtensionTonelli

/-! ## Borel -/
section ExtensionBorel
open scoped BoundedContinuousFunction
open MeasureTheory Set Filter Topology
namespace Sampling.Multipliers
noncomputable section

variable (S : Type*) [MeasurableSpace S] [TopologicalSpace S]

def bounded : Subalgebra ℂ (S →ᵇ ℂ) where
  carrier := {f | Measurable (f : S → ℂ)}
  algebraMap_mem' := fun c => (measurable_const : Measurable fun _ : S => c)
  zero_mem' := (measurable_const : Measurable fun _ : S => (0:ℂ))
  one_mem' := (measurable_const : Measurable fun _ : S => (1:ℂ))
  add_mem' := fun {_ _} hf hg => Measurable.add hf hg
  mul_mem' := fun {_ _} hf hg => Measurable.mul hf hg

instance bComplete : CompleteSpace (bounded S) := by
  apply IsComplete.completeSpace_coe
  apply IsClosed.isComplete
  apply IsSeqClosed.isClosed
  intro u v hu hv
  apply measurable_of_tendsto_metrizable (f := fun n => (u n : S → ℂ)) hu
  exact tendsto_pi_nhds.mpr (fun s =>
    ((BoundedContinuousFunction.lipschitz_eval_const (β := ℂ) s).continuous.tendsto _).comp hv)

variable {S}
def lookup (s : S) : bounded S →ₐ[ℂ] ℂ where
  toFun f := f.val s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [DiscreteTopology S]
def mk (f : S → ℂ) (h : Measurable f) (K : ℝ) (bd : ∀ s, ‖f s‖ ≤ K) : bounded S :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f K bd,h⟩

theorem build {l : S → ℂ} (hl : Measurable l) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ s, (l s).re ≤ M) (hi : ∀ s, |(l s).im| ≤ M) :
    ∃ U : ℂ → bounded S, PowerModel lookup l U M := by
  have curve (z : ℂ) : ∃ v : bounded S, 0 < z.re → ∀ s, lookup s v = Complex.exp (z*l s) := by
    by_cases h : 0 < z.re
    · refine ⟨mk (fun s => Complex.exp (z*l s)) (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hl)) (Real.exp (z.re*M + |z.im| * M)) ?_,fun _ _ => rfl⟩
      intro s
      rw [Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,sub_eq_add_neg]
      apply add_le_add (mul_le_mul_of_nonneg_left (hu s) h.le)
      exact (neg_le_abs _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hi s) (abs_nonneg _))
    exact ⟨0,fun a => False.elim (h a)⟩
  choose U u using curve
  refine ⟨U,?_,?_,hm,hu,hi,?_,u⟩
  · intro i
    exact (BoundedContinuousFunction.lipschitz_eval_const i).continuous.comp continuous_subtype_val
  · intro x r hr h
    exact (BoundedContinuousFunction.norm_le (f := x.val) hr).mpr h
  intro n
  let a := fun s => if -(n:ℝ) ≤ (l s).re then l s else -(n:ℂ)
  have ha : Measurable a := Measurable.ite
    (measurableSet_le measurable_const (Complex.continuous_re.measurable.comp hl)) hl measurable_const
  refine ⟨mk a ha (n + M + M) ?_,fun _ => rfl⟩
  intro s
  unfold a
  split
  · next hs =>
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
        (abs_le.mpr ⟨by linarith,by linarith [hu s]⟩) (hi s))
  · rw [norm_neg,Complex.norm_natCast]
    linarith

#print axioms build
end
end Sampling.Multipliers
end ExtensionBorel

/-! ## Realize -/
section ExtensionRealize
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace Sampling.Multipliers
noncomputable section
variable {S X : Type*} [MeasurableSpace S] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {μ : Measure S} (B : X ≃ₗᵢ[ℝ] Lp ℂ 2 μ) {D : Set S} (hd : MeasurableSet D)

section Calculus
variable [TopologicalSpace S]

def coef (D : Set S) (a : bounded S) := D.indicator a.val

lemma coef_bound (D : Set S) (a : bounded S) (s : S) : ‖coef D a s‖ ≤ ‖a‖ := by
  by_cases h : s ∈ D
  · rw [coef,indicator_of_mem h]
    exact a.val.norm_coe_le_norm s
  simp [coef,h]

def action (a : bounded S) (x : X) : X := B.symm
  (((Lp.memLp (B x)).of_le_mul (c := ‖a‖)
    (((show Measurable (a.val : S → ℂ) from a.property).indicator hd).aestronglyMeasurable.mul
      (Lp.memLp (B x)).aestronglyMeasurable)
    (Eventually.of_forall fun s => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (coef_bound D a s) (norm_nonneg _))).toLp _)

lemma coordinates (a : bounded S) (x : X) :
    (B (action B hd a x) : S → ℂ) =ᵐ[μ] fun s => coef D a s * B x s := by
  rw [action,LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

lemma action_bound (a : bounded S) (x : X) : ‖action B hd a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [← B.norm_map (action B hd a x),← B.norm_map x]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coordinates B hd a x] with s hs
  rw [hs,norm_mul]
  exact mul_le_mul_of_nonneg_right (coef_bound D a s) (norm_nonneg _)

def act (a : bounded S) : Operator X := LinearMap.mkContinuous
  ({ toFun := action B hd a
     map_add' := by
       intro x y
       apply B.injective
       rw [map_add]
       apply Lp.ext
       filter_upwards [coordinates B hd a (x+y),coordinates B hd a x,coordinates B hd a y,
         Lp.coeFn_add (B x) (B y),Lp.coeFn_add (B (action B hd a x)) (B (action B hd a y))]
         with s h1 h2 h3 h4 h5
       rw [h1,h5,Pi.add_apply,h2,h3,map_add,h4,Pi.add_apply,mul_add]
     map_smul' := by
       intro c x
       change action B hd a (c • x) = c • action B hd a x
       apply B.injective
       rw [map_smul]
       apply Lp.ext
       filter_upwards [coordinates B hd a (c • x),coordinates B hd a x,Lp.coeFn_smul c (B x),
         Lp.coeFn_smul c (B (action B hd a x))] with s h1 h2 h3 h4
       rw [h1,h4,Pi.smul_apply,h2,map_smul,h3,Pi.smul_apply,mul_smul_comm]
   } : X →ₗ[ℝ] X) ‖a‖ (action_bound B hd a)

def calculus : bounded S →L[ℝ] Operator X := LinearMap.mkContinuous
  ({ toFun := act B hd
     map_add' := by
       intro a b
       apply ContinuousLinearMap.ext
       intro x
       change action B hd (a+b) x = action B hd a x + action B hd b x
       apply B.injective
       rw [map_add]
       apply Lp.ext
       filter_upwards [coordinates B hd (a+b) x,coordinates B hd a x,coordinates B hd b x,
         Lp.coeFn_add (B (action B hd a x)) (B (action B hd b x))] with s h1 h2 h3 h4
       rw [h1,h4,Pi.add_apply,h2,h3]
       by_cases h : s ∈ D
       · simp only [coef,indicator_of_mem h]
         exact add_mul _ _ _
       simp [coef,h]
     map_smul' := by
       intro c a
       apply ContinuousLinearMap.ext
       intro x
       change action B hd (c • a) x = c • action B hd a x
       apply B.injective
       rw [map_smul]
       apply Lp.ext
       filter_upwards [coordinates B hd (c • a) x,coordinates B hd a x,
         Lp.coeFn_smul c (B (action B hd a x))] with s h1 h2 h3
       rw [h1,h3,Pi.smul_apply,h2]
       by_cases h : s ∈ D
       · simp only [coef,indicator_of_mem h]
         exact smul_mul_assoc c (a.val s) (B x s)
       simp [coef,h]
   } : bounded S →ₗ[ℝ] Operator X) 1 (fun a => by
     rw [one_mul]
     exact (act B hd a).opNorm_le_bound (norm_nonneg _) (action_bound B hd a))

lemma compose (a b : bounded S) (x : X) :
    calculus B hd (a*b) x = calculus B hd b (calculus B hd a x) := by
  apply B.injective
  apply Lp.ext
  change (B (action B hd (a*b) x) : S → ℂ) =ᵐ[μ] (B (action B hd b (action B hd a x)) : S → ℂ)
  filter_upwards [coordinates B hd (a*b) x, coordinates B hd b (action B hd a x),
    coordinates B hd a x] with s h1 h2 h3
  rw [h1,h2,h3]
  by_cases h : s ∈ D
  · simp only [coef,indicator_of_mem h]
    change a.val s * b.val s * B x s = _
    ring
  simp [coef,h]
end Calculus

include hd in
theorem spectral_coordinates [CompleteSpace X] {I : Type*} [Countable I] (l : S → ℂ)
    (hl : Measurable l) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ s, (l s).re ≤ M) (hi : ∀ s, |(l s).im| ≤ M)
    (V : ℝ → X →L[ℂ] X) (start : ∀ x, V 0 x = x)
    (rep : ∀ t : ℝ, 0 < t → ∀ x, (B (ContinuousLinearMap.adjoint (V t) x) : S → ℂ) =ᵐ[μ]
      fun s => D.indicator (fun j => Complex.exp (t*l j)) s * B x s)
    (g : I → X) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hl' : 0 < L) : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) L := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  obtain ⟨U,h⟩ := build hl hm hu hi
  letI : NormedAlgebra ℚ (bounded S) := .restrictScalars ℚ ℂ (bounded S)
  refine measured_spectral_window h (calculus B hd) (compose B hd) V start ?_ g ht frame L hl'
  intro t ht'
  apply ContinuousLinearMap.ext
  intro x
  apply B.injective
  apply Lp.ext
  have eq : ((U (t:ℂ)).val : S → ℂ) = fun j => Complex.exp (t*l j) :=
    funext (h.law (t:ℂ) (by simpa using ht'))
  refine (rep t ht' x).trans ?_
  have he := coordinates B hd (U (t:ℂ)) x
  unfold coef at he
  rw [eq] at he
  exact he.symm

#print axioms coef_bound
#print axioms coordinates
#print axioms action_bound
#print axioms compose
#print axioms spectral_coordinates
end
end Sampling.Multipliers
end ExtensionRealize

/-! ## Scalar -/
section ExtensionScalar
open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Sampling.Transport
noncomputable section

theorem countable_basis : ∃ (w : Set H), Countable w ∧ Nonempty (HilbertBasis w ℂ H) := by
  classical
  haveI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  haveI : SecondCountableTopology H := by infer_instance
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ H
  haveI : DiscreteTopology w := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro i
    have ct : Continuous (fun j : w => ⟪b i,b j⟫_ℂ) := by
      apply continuous_const.inner
      rw [hb]
      exact continuous_subtype_val
    have eq : ({i} : Set w) = {j | ⟪b i,b j⟫_ℂ ≠ 0} := by
      ext j
      simp [orthonormal_iff_ite.mp b.orthonormal,eq_comm]
    rw [eq]
    exact isOpen_ne_fun ct continuous_const
  exact ⟨w,separableSpace_iff_countable.mp inferInstance,⟨b⟩⟩

theorem parseval_real {J : Type*} (b : HilbertBasis J ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  have eq (i : J) : (⟪x,b i⟫_ℂ * ⟪b i,x⟫_ℂ).re = ‖⟪b i,x⟫_ℂ‖^2 := by
    rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hs := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,eq,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] using hs

theorem scalar_translation :
    ∃ (w : Set H) (_ : Countable w) (g : w → H) (V : ℝ → H →L[ℂ] H),
    (∀ x, V 0 x = x) ∧ (∀ s t x, V (s+t) x = V s (V t x)) ∧
    (∀ x, Continuous (fun t => V t x)) ∧ (∀ t x, ‖V t x‖ = ‖x‖) ∧
    (∀ t x, HasSum (fun i => ‖⟪x,V t (g i)⟫_ℂ‖^2) (‖sensor (shift t x)‖^2)) ∧
    (∀ x, ‖x‖^2 ≤ (∫ t in (0:ℝ)..4, ∑' i, ‖⟪x,V t (g i)⟫_ℂ‖^2) ∧
      (∫ t in (0:ℝ)..4, ∑' i, ‖⟪x,V t (g i)⟫_ℂ‖^2) ≤ 4*‖x‖^2) ∧
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ ∫ t in (0:ℝ)..1, ∑' i, ‖⟪x,V t (g i)⟫_ℂ‖^2 := by
  obtain ⟨w,cw,⟨b⟩⟩ := countable_basis
  let g := fun i => ContinuousLinearMap.adjoint sensor (b i)
  let V := fun t : ℝ => shift (-t)
  have hz := translation_counterexample.1
  have eq (t : ℝ) (x : H) (i : w) :
      ‖⟪x,V t (g i)⟫_ℂ‖ = ‖⟪b i,sensor (shift t x)⟫_ℂ‖ := by
    let S : H →ₗᵢ[ℂ] H := ⟨(shift t).toLinearMap,isometry t⟩
    rw [← S.inner_map_map]
    change ‖⟪shift t x,shift t (shift (-t) (g i))⟫_ℂ‖ = _
    rw [← group_law,add_neg_cancel,hz,norm_inner_symm]
    exact congrArg norm (ContinuousLinearMap.adjoint_inner_left sensor _ _)
  have hs (t : ℝ) (x : H) : HasSum (fun i => ‖⟪x,V t (g i)⟫_ℂ‖^2)
      (‖sensor (shift t x)‖^2) := by
    simp_rw [eq]
    exact parseval_real b _
  refine ⟨w,cw,g,V,by simpa [V] using hz,?_,fun x => (strong x).comp continuous_neg,
    fun t x => isometry (-t) x,hs,?_,?_⟩
  · intro s t x
    simp only [V,neg_add,group_law]
  · intro x
    simp_rw [fun t => (hs t x).tsum_eq]
    exact long_record x
  · simp_rw [fun t x => (hs t x).tsum_eq]
    exact translation_counterexample.2.2.2.2.2
#print axioms countable_basis
#print axioms parseval_real
#print axioms scalar_translation
end
end Sampling.Transport
end ExtensionScalar

/-! ## Sections -/
section ExtensionSections
open scoped InnerProductSpace ComplexConjugate
open Set Finset
namespace Sampling
noncomputable section
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
lemma coefficient_norm (e : J → H) (orth : Orthonormal ℂ e) (S : Finset J) (c : J → ℂ) :
    ‖∑ j ∈ S, c j • e j‖^2 = ∑ j ∈ S, ‖c j‖^2 := by
  have he := orth.inner_sum c c S
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,he,Complex.ofReal_sum]
  exact sum_congr rfl (fun j _ => by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq])

theorem finite_matrices_iff (e : J → H) (orth : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (v : I → H) :
    SumFrame (fun i x => ‖⟪v i, x⟫_ℂ‖^2) ↔
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    (∀ (S : Finset J) (F : Finset I) (c : J → ℂ),
      ∑ i ∈ F, ‖∑ j ∈ S, c j * ⟪v i,e j⟫_ℂ‖^2 ≤ B * ∑ j ∈ S, ‖c j‖^2) ∧
    ∀ S : Finset J, ∃ F : Finset I, ∀ c : J → ℂ,
      a * ∑ j ∈ S, ‖c j‖^2 ≤ ∑ i ∈ F, ‖∑ j ∈ S, c j * ⟪v i,e j⟫_ℂ‖^2 := by
  classical
  let C := fun i => (innerSL ℂ (v i)).restrictScalars ℝ
  let D := Submodule.span ℂ (Set.range e)
  constructor
  · intro fr
    obtain ⟨a,B,ha,hB,up,lo⟩ := (orbit_cut_iff v _ hd).mp fr
    refine ⟨a,B,ha,hB,?_,?_⟩
    · intro S F c
      have mem : ∑ j ∈ S, c j • e j ∈ D :=
        D.sum_mem fun j _ => D.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
      simpa only [inner_sum,inner_smul_right,coefficient_norm e orth] using up F _ mem
    intro S
    let P := Submodule.span ℂ (e '' (↑S : Set J))
    haveI : FiniteDimensional ℂ P :=
      FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image e)
    haveI : ProperSpace P := FiniteDimensional.proper ℂ P
    have le : P ≤ D := Submodule.span_mono (Set.image_subset_range _ _)
    let K := ((↑) : P → H) '' Metric.sphere (0:P) 1
    have hk : IsCompact K := (isCompact_sphere (0:P) 1).image continuous_subtype_val
    have kz : (0:H) ∉ K := by
      rintro ⟨x,hx,hz⟩
      have zx : x = 0 := Subtype.ext hz
      simp [zx] at hx
    obtain ⟨F,hF⟩ := lo K hk (by rintro _ ⟨x,_,rfl⟩;exact le x.property) kz
    refine ⟨F,fun c => ?_⟩
    let y := ∑ j ∈ S, c j • e j
    have hy : y ∈ P := P.sum_mem fun j hj =>
      P.smul_mem _ (Submodule.subset_span (Set.mem_image_of_mem e hj))
    have goal : a * ‖y‖^2 ≤ ∑ i ∈ F, ‖⟪v i,y⟫_ℂ‖^2 := by
      by_cases yz : y = 0
      · simp [yz]
      let r : ℂ := (↑‖y‖)⁻¹
      have ry : ‖r • y‖ = 1 := by
        simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr yz)]
      have h := hF (r • y) ⟨⟨_,P.smul_mem r hy⟩,by
        rw [Metric.mem_sphere,dist_zero_right];exact ry,rfl⟩
      simp only [norm_smul,inner_smul_right,norm_mul,mul_pow,← Finset.mul_sum] at h
      have pr : 0 < ‖r‖ := by
        simp [r,norm_pos_iff.mpr yz]
      apply le_of_mul_le_mul_left _ (pow_pos pr 2)
      convert h using 1
      ring
    simpa only [y,inner_sum,inner_smul_right,coefficient_norm e orth] using goal
  rintro ⟨a,B,ha,hB,up,lo⟩
  apply (dense_cut_iff C _ hd).mpr
  refine ⟨a,B,ha,hB,?_,?_⟩
  · intro F x hx
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    change ∑ i ∈ F, ‖⟪v i,∑ j ∈ c.support, c j • e j⟫_ℂ‖^2 ≤
      B * ‖∑ j ∈ c.support, c j • e j‖^2
    simp only [inner_sum,inner_smul_right,coefficient_norm e orth]
    exact up _ _ c
  intro x hx
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨F,hF⟩ := lo c.support
  refine ⟨F,?_⟩
  change a * ‖∑ j ∈ c.support, c j • e j‖^2 ≤
    ∑ i ∈ F, ‖⟪v i,∑ j ∈ c.support, c j • e j⟫_ℂ‖^2
  simp only [inner_sum,inner_smul_right,coefficient_norm e orth]
  exact hF c
#print axioms coefficient_norm
#print axioms finite_matrices_iff
end
end Sampling
end ExtensionSections

/-! ## Rows -/
section ExtensionRows
open Finset Filter Topology
namespace Sampling
noncomputable section
variable {𝕜 Y W : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

def RowBound (L : ℕ → Y →L[𝕜] W) (K : ℝ) : Prop :=
  ∀ (S : Finset ℕ) (y : ℕ → Y), (∀ j, ‖y j‖ ≤ 1) → ‖∑ j ∈ S, L j (y j)‖ ≤ K

theorem row_tails {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (ε : ℝ) (he : 0 < ε) :
    ∃ S : Finset ℕ, ∀ F, Disjoint F S → ∀ y : ℕ → Y, (∀ j, ‖y j‖ ≤ 1) →
      ‖∑ j ∈ F, L j (y j)‖ < ε := by
  by_contra! bad
  have large (n : ℕ) : ∃ (S : Finset ℕ) (y : ℕ → Y), (∀ j, ‖y j‖ ≤ 1) ∧
      n * ε^2 ≤ ‖∑ j ∈ S, L j (y j)‖^2 := by
    induction n with
    | zero => exact ⟨∅,fun _ => 0,by simp⟩
    | succ n ih =>
      obtain ⟨S,y,hy,hn⟩ := ih
      obtain ⟨F,hd,z,hz,hf⟩ := bad S
      let u := ∑ j ∈ S, L j (y j)
      let v := ∑ j ∈ F, L j (z j)
      have pick : ∃ w : ℕ → Y, (∀ j, ‖w j‖ ≤ 1) ∧
          ‖u‖^2 + ‖v‖^2 ≤ ‖u + ∑ j ∈ F, L j (w j)‖^2 := by
        by_cases pr : ‖u‖^2 + ‖v‖^2 ≤ ‖u + v‖^2
        · exact ⟨z,hz,pr⟩
        refine ⟨fun j => -z j,fun j => by simpa using hz j,?_⟩
        simp only [map_neg,sum_neg_distrib,← sub_eq_add_neg]
        change _ ≤ ‖u - v‖^2
        nlinarith [parallelogram_law_with_norm 𝕜 u v]
      obtain ⟨w,hw,hv⟩ := pick
      let a := fun j => if j ∈ S then y j else w j
      refine ⟨S ∪ F,a,fun j => by unfold a; split; exact hy j; exact hw j,?_⟩
      have sy : ∑ j ∈ S, L j (a j) = u :=
        sum_congr rfl fun j hj => by simp [a,hj]
      have fw : ∑ j ∈ F, L j (a j) = ∑ j ∈ F, L j (w j) := by
        exact sum_congr rfl fun j hj => by simp [a,disjoint_left.mp hd hj]
      rw [sum_union hd.symm,sy,fw,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hn (pow_le_pow_left₀ he.le hf 2)).trans hv
  obtain ⟨n,hn⟩ := exists_nat_gt (K^2/ε^2)
  obtain ⟨S,y,hy,hb⟩ := large n
  exact ((div_lt_iff₀ (sq_pos_of_pos he)).mp hn).not_ge
    (hb.trans (pow_le_pow_left₀ (norm_nonneg _) (h S y hy) 2))

theorem row_scaled {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (S : Finset ℕ) (y : ℕ → Y) {R : ℝ} (hr : 0 < R) (hy : ∀ j, ‖y j‖ ≤ R) :
    ‖∑ j ∈ S, L j (y j)‖ ≤ R * K := by
  let z := fun j => (↑R : 𝕜)⁻¹ • y j
  have hz (j : ℕ) : ‖z j‖ ≤ 1 := by
    rw [show ‖z j‖ = ‖(↑R : 𝕜)⁻¹ • y j‖ from rfl,norm_smul,norm_inv,
      RCLike.norm_ofReal,abs_of_pos hr, inv_mul_le_iff₀ hr,mul_one]
    exact hy j
  have tmp := h S z hz
  simp only [z,map_smul,← Finset.smul_sum,norm_smul,norm_inv,RCLike.norm_ofReal,
    abs_of_pos hr] at tmp
  exact (inv_mul_le_iff₀ hr).mp tmp

variable [CompleteSpace W]
theorem row_convergence {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (y : ℕ → Y) {R : ℝ} (hr : 0 < R) (hy : ∀ j, ‖y j‖ ≤ R) :
    Summable (fun j => L j (y j)) ∧ ‖∑' j, L j (y j)‖ ≤ R * K := by
  have sm : Summable (fun j => L j (y j)) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε he
    obtain ⟨S,hS⟩ := row_tails h (ε/R) (div_pos he hr)
    refine ⟨S,fun F hd => ?_⟩
    have tmp := hS F hd (fun j => (↑R : 𝕜)⁻¹ • y j) (fun j => by
      rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos hr,
          inv_mul_le_iff₀ hr,mul_one]
      exact hy j)
    simp only [map_smul,← Finset.smul_sum,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_pos hr] at tmp
    rwa [inv_mul_eq_div,div_lt_div_iff_of_pos_right hr] at tmp
  exact ⟨sm,le_of_tendsto sm.hasSum.norm (Eventually.of_forall fun S => row_scaled h S y hr hy)⟩
#print axioms row_tails
#print axioms row_scaled
#print axioms row_convergence
end
end Sampling

namespace Sampling
open Finset Filter Topology
variable {𝕜 Y W : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- Approximation by any bounded sequence of records agreeing on longer prefixes. -/
theorem row_extension {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (y : ℕ → Y) (w : W) {R : ℝ} (hr : 0 < R) (hy : ∀ j, ‖y j‖ ≤ R)
    (approx : ∀ S : Finset ℕ, ∃ z : ℕ → Y, (∀ j, ‖z j‖ ≤ R) ∧
      (∀ j ∈ S, z j = y j) ∧ HasSum (fun j => L j (z j)) w) :
    HasSum (fun j => L j (y j)) w := by
  obtain ⟨sm,_⟩ := row_convergence h y hr hy
  suffices eq : ∑' j, L j (y j) = w by rw [← eq];exact sm.hasSum
  by_contra ne
  let ε := ‖(∑' j, L j (y j)) - w‖
  have he : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hp : 0 < R+R := by positivity
  obtain ⟨S,hS⟩ := row_tails h (ε/2/(R+R)) (by positivity)
  obtain ⟨z,hz,agree,ex⟩ := approx S
  have le : ε ≤ ε/2 := by
    apply le_of_tendsto (sm.hasSum.sub ex).norm
    apply Eventually.of_forall
    intro F
    let d := fun j => y j - z j
    have eq : (∑ j ∈ F, (L j (y j) - L j (z j))) = ∑ j ∈ F \ S, L j (d j) := by
      symm
      simp only [d,map_sub]
      apply sum_subset sdiff_subset
      intro i hi hn
      have mem : i ∈ S := by simpa [hi] using hn
      rw [agree i mem,sub_self]
    have b (j : ℕ) : ‖d j‖ ≤ R+R := (norm_sub_le _ _).trans (add_le_add (hy j) (hz j))
    have tmp := hS (F \ S) sdiff_disjoint (fun j => (↑(R+R) : 𝕜)⁻¹ • d j) (fun j => by
      rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
      exact b j)
    simp only [map_smul,← Finset.smul_sum,norm_smul,norm_inv,RCLike.norm_ofReal,
      abs_of_pos hp,inv_mul_eq_div,div_lt_div_iff_of_pos_right hp] at tmp
    rw [eq]
    exact tmp.le
  exact (half_lt_self he).not_ge le
#print axioms row_extension
end Sampling
end ExtensionRows

/-! ## FilterAll -/
section ExtensionFilterAll
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {𝕜 Y W J : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

def atom (j : ℕ) (z : Y) : ℕ →ᵇ Y :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if i = j then z else 0)
    ‖z‖ (fun i => by dsimp only; split; exact le_rfl; simp)
lemma atom_sum (S : Finset ℕ) (y : ℕ → Y) (i : ℕ) :
    (∑ j ∈ S, atom j (y j)) i = if i ∈ S then y i else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [sum_insert hj,BoundedContinuousFunction.add_apply,ih]
    change (if i = j then y j else 0) + _ = _
    by_cases h : i = j
    · simp [h,hj]
    simp [h]

variable (P : Submodule 𝕜 (ℕ →ᵇ Y)) (hP : ∀ j z, atom j z ∈ P)
def embed (hP : ∀ j z, atom j z ∈ P) (j : ℕ) : Y →L[𝕜] P :=
  LinearMap.mkContinuous
    ({toFun := fun z => ⟨atom j z,hP j z⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        ext i
        change (if i = j then x+y else 0) = (if i = j then x else 0) + (if i = j then y else 0)
        split <;> simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        ext i
        change (if i = j then c • x else 0) = c • (if i = j then x else 0)
        split <;> simp
      } : Y →ₗ[𝕜] P) 1 (fun z => by
        rw [one_mul]
        change ‖atom j z‖ ≤ ‖z‖
        apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
        intro i
        change ‖if i = j then z else 0‖ ≤ _
        split <;> simp)

lemma crop (hP : ∀ j z, atom j z ∈ P) (S : Finset ℕ) (y : ℕ → Y) (i : ℕ) :
    ((∑ j ∈ S, embed P hP j (y j) : P) : ℕ →ᵇ Y) i = if i ∈ S then y i else 0 := by
  rw [Submodule.coe_sum]
  exact atom_sum S y i

lemma decay_sum (hP : ∀ j z, atom j z ∈ P) (y : P)
    (van : Tendsto (y.val : ℕ → Y) atTop (𝓝 0)) :
    HasSum (fun j => embed P hP j (y.val j)) y := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp van (ε/2) (half_pos he))
  filter_upwards [eventually_ge_atTop (range n)] with S hs
  apply lt_of_le_of_lt _ (half_lt_self he)
  change dist ((∑ j ∈ S, embed P hP j (y.val j) : P) : ℕ →ᵇ Y) y.val ≤ _
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro i
  rw [crop]
  split
  · simpa using (half_pos he).le
  next hi =>
    rw [dist_comm]
    exact (hn i (Nat.le_of_not_gt fun lt => hi (hs (mem_range.mpr lt)))).le

include hP in
theorem row_necessary (D : P →L[𝕜] W) {K : ℝ} (hk : ‖D‖ ≤ K) :
    ∃ L : ℕ → Y →L[𝕜] W, RowBound L K ∧ ∀ y : P,
      Tendsto (y.val : ℕ → Y) atTop (𝓝 0) → HasSum (fun j => L j (y.val j)) (D y) := by
  refine ⟨fun j => D.comp (embed P hP j),?_,fun y van => (decay_sum P hP y van).mapL D⟩
  intro S y hy
  simp only [ContinuousLinearMap.comp_apply, ← map_sum]
  have unit : ‖(∑ j ∈ S, embed P hP j (y j) : P)‖ ≤ 1 := by
    change ‖((∑ j ∈ S, embed P hP j (y j) : P) : ℕ →ᵇ Y)‖ ≤ 1
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro i
    rw [crop]
    split
    · exact hy i
    simp
  exact (D.le_opNorm_of_le unit).trans (by simpa using hk)

variable [CompleteSpace W]
def extendRow {K : ℝ} {L : ℕ → Y →L[𝕜] W} (h : RowBound L K) : (ℕ →ᵇ Y) →L[𝕜] W :=
  let sm := fun y : ℕ →ᵇ Y => (row_convergence h y (show 0 < ‖y‖+1 by positivity)
    (fun i => (y.norm_coe_le_norm i).trans (by linarith))).1
  LinearMap.mkContinuous
    ({toFun := fun y => ∑' j, L j (y j)
      map_add' := by
        intro x y
        simp only [BoundedContinuousFunction.add_apply,map_add]
        exact (sm x).tsum_add (sm y)
      map_smul' := by
        intro c x
        change (∑' j, L j ((c • x) j)) = c • ∑' j, L j (x j)
        simp only [BoundedContinuousFunction.smul_apply,map_smul]
        exact ((sm x).hasSum.const_smul c).tsum_eq
     } : (ℕ →ᵇ Y) →ₗ[𝕜] W) K (fun y => by
       change ‖∑' j, L j (y j)‖ ≤ _
       by_cases hy : y = 0
       · simp [hy]
       rw [mul_comm]
       exact (row_convergence h y (norm_pos_iff.mpr hy) y.norm_coe_le_norm).2)

theorem row_iff (hP : ∀ j z, atom j z ∈ P) (y : J → P) (w : J → W)
    (van : ∀ i, Tendsto ((y i).val : ℕ → Y) atTop (𝓝 0)) {K : ℝ} (hk : 0 ≤ K) :
    (∃ D : P →L[𝕜] W, ‖D‖ ≤ K ∧ ∀ i, D (y i) = w i) ↔
    ∃ L : ℕ → Y →L[𝕜] W, RowBound L K ∧ ∀ i, HasSum (fun j => L j ((y i).val j)) (w i) := by
  constructor
  · rintro ⟨D,bd,correct⟩
    obtain ⟨L,h,tests⟩ := row_necessary P hP D bd
    exact ⟨L,h,fun i => by rw [← correct];exact tests _ (van i)⟩
  rintro ⟨L,h,tests⟩
  have bound : ‖extendRow h‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hk
    intro x
    change ‖∑' j, L j (x j)‖ ≤ _
    by_cases hx : x = 0
    · simp [hx]
    rw [mul_comm]
    exact (row_convergence h x (norm_pos_iff.mpr hx) x.norm_coe_le_norm).2
  refine ⟨(extendRow h).comp P.subtypeL,?_,fun i => (tests i).tsum_eq⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro x
  exact ((extendRow h).le_opNorm x.val).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

#print axioms atom_sum
#print axioms crop
#print axioms decay_sum
#print axioms row_necessary
#print axioms row_iff
end
end Sampling.Filters


namespace Sampling.Filters
open Filter Topology Finset
open scoped BoundedContinuousFunction
noncomputable section
variable {𝕜 Y W J : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

def suffix (y : ℕ →ᵇ Y) (n : ℕ) := y.compContinuous ⟨fun j => n+j,continuous_of_discreteTopology⟩
def slide (D : (ℕ →ᵇ Y) →L[𝕜] W) (y : ℕ →ᵇ Y) : ℕ →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => D (suffix y n))
    (‖D‖*‖y‖) (fun n => D.le_opNorm_of_le
      ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun j => y.norm_coe_le_norm (n+j)))
def allRows (D : (ℕ →ᵇ Y) →L[𝕜] W) : (ℕ →ᵇ Y) →L[𝕜] (ℕ →ᵇ W) :=
  LinearMap.mkContinuous
    ({toFun := slide D
      map_add' := by
        intro x y
        ext n
        change D (suffix (x+y) n) = D (suffix x n) + D (suffix y n)
        rw [← map_add]
        congr 1
      map_smul' := by
        intro c x
        ext n
        change D (suffix (c • x) n) = c • D (suffix x n)
        rw [← map_smul]
        congr 1
      } : (ℕ →ᵇ Y) →ₗ[𝕜] (ℕ →ᵇ W)) ‖D‖ (fun y =>
        (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n =>
          D.le_opNorm_of_le ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
            fun j => y.norm_coe_le_norm (n+j)))

/-- Existence of a decoder on a measurement subspace for decaying test records
is equivalent to existence on all bounded records, with simultaneous recovery
at every shift of every uniformly approximable pair. -/
theorem complete_filter (P : Submodule 𝕜 (ℕ →ᵇ Y)) (hP : ∀ j z, atom j z ∈ P)
    (y : J → P) (w : J → W) (van : ∀ i, Tendsto ((y i).val : ℕ → Y) atTop (𝓝 0))
    {K : ℝ} (hk : 0 ≤ K) :
    (∃ D : P →L[𝕜] W, ‖D‖ ≤ K ∧ ∀ i, D (y i) = w i) ↔
    ∃ D : (ℕ →ᵇ Y) →L[𝕜] W, ‖D‖ ≤ K ∧ (∀ i, D (y i).val = w i) ∧
      ‖allRows D‖ ≤ K ∧ ∀ (x : ℕ →ᵇ Y) (n : ℕ) (v : W) (R : ℝ), 0 < R →
        (∀ S : Finset ℕ, ∃ (F : Finset J) (c : J → 𝕜),
          ‖∑ i ∈ F, c i • (y i).val‖ ≤ R ∧
          (∀ j ∈ S, (∑ i ∈ F, c i • (y i).val : ℕ →ᵇ Y) j = x (n+j)) ∧
          ∑ i ∈ F, c i • w i = v) → allRows D x n = v := by
  rw [row_iff P hP y w van hk]
  constructor
  · rintro ⟨L,h,tests⟩
    let D := extendRow h
    have bd : ‖D‖ ≤ K := by
      apply ContinuousLinearMap.opNorm_le_bound _ hk
      intro x
      change ‖∑' j, L j (x j)‖ ≤ _
      by_cases hx : x = 0
      · simp [hx]
      rw [mul_comm]
      exact (row_convergence h x (norm_pos_iff.mpr hx) x.norm_coe_le_norm).2
    have corr (i : J) : D (y i).val = w i := (tests i).tsum_eq
    refine ⟨D,bd,corr,?_,?_⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ hk
      intro x
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro n
      exact (D.le_opNorm_of_le ((BoundedContinuousFunction.norm_le (f := suffix x n) (norm_nonneg x)).mpr (fun j => x.norm_coe_le_norm (n+j)))).trans
          (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
    intro x n v R hr approx
    have hx (j : ℕ) : ‖x (n+j)‖ ≤ R := by
      obtain ⟨F,c,le,agree,_⟩ := approx {j}
      rw [← agree j (mem_singleton_self _)]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans le
    change (∑' j, L j (x (n+j))) = v
    apply HasSum.tsum_eq
    apply row_extension h _ _ hr hx
    intro S
    obtain ⟨F,c,le,agree,correct⟩ := approx S
    let z : ℕ →ᵇ Y := ∑ i ∈ F, c i • (y i).val
    have bz (j) := (z.norm_coe_le_norm j).trans le
    refine ⟨z,bz,agree,?_⟩
    have eq : D z = v := by
      simp only [z,map_sum,map_smul,corr,correct]
    rw [← eq]
    exact (row_convergence h z hr bz).1.hasSum
  rintro ⟨D,bd,corr,_⟩
  apply (row_iff P hP y w van hk).mp
  refine ⟨D.comp P.subtypeL,?_,corr⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro x
  exact (D.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
#print axioms complete_filter
end
end Sampling.Filters
end ExtensionFilterAll

/-! ## WeakFull -/
section ExtensionWeakFull
open MeasureTheory Set Finset
namespace Sampling.Bins
noncomputable section

variable {J : Type*} {l r : ℝ}
def state (s : Finset J) (τ : J → ℝ) (a : J → ℂ) (b : ℝ → ℂ) (t : ℝ) :=
  b t + ∑ j ∈ s, if τ j ≤ t then a j else 0

lemma step_integral (φ d : ℝ → ℂ) (hd : ∀ t, HasDerivAt φ (d t) t)
    (hc : Continuous d) {u : ℝ} (hu : u ∈ Ioc l r) (a : ℂ) :
    IntervalIntegrable ((Ici u).indicator fun t => d t * a) volume l r ∧
    (∫ t in l..r, (Ici u).indicator (fun v => d v * a) t) = (φ r - φ u) * a := by
  have le := hu.1.le.trans hu.2
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp
      ((hc.mul continuous_const).intervalIntegrable l r)).indicator measurableSet_Ici
  rw [intervalIntegral.integral_of_le le,MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
  have eq : Ici u ∩ Ioc l r = Icc u r := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.1.trans_le h.1,h.2⟩⟩
  rw [eq,← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le hu.2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) (hc.intervalIntegrable u r)]

def reading (l r : ℝ) (φ d z f : ℝ → ℂ) : ℂ :=
  φ r * z r - φ l * z l - ∫ t in l..r, (d t * z t + φ t * f t)

theorem triangle (h : l ≤ r) (φ d f : ℝ → ℂ) (hd : ∀ t, HasDerivAt φ (d t) t)
    (hc : Continuous d) (hf : IntervalIntegrable f volume l r) :
    (∫ t in l..r, d t * ∫ u in l..t, f u) =
      ∫ u in l..r, (φ r - φ u) * f u := by
  let μ := volume.restrict (Ioc l r)
  let g := fun t u : ℝ => if u ≤ t then d t * f u else 0
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    have a : Integrable d μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp
      (hc.intervalIntegrable l r)
    have b : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp hf
    exact (a.mul_prod b).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change d t * (∫ u in l..t, f u) = ∫ u in Ioc l r, g t u
    rw [← intervalIntegral.integral_of_le h]
    have eg : g t = {u | u ≤ t}.indicator (fun u => d t * f u) := by
      ext u
      simp [g,Set.indicator]
    rw [eg,intervalIntegral.integral_indicator ⟨ht.1.le,ht.2⟩,intervalIntegral.integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have eg : (fun t => g t u) = (Ici u).indicator (fun t => d t * f u) := by
      ext t
      simp [g,Set.indicator]
    change (∫ t in Ioc l r, g t u) = (φ r - φ u) * f u
    rw [← intervalIntegral.integral_of_le h,eg]
    exact (step_integral φ d hd hc hu (f u)).2

def Drift (l r : ℝ) (b f : ℝ → ℂ) : Prop :=
  ∀ t ∈ uIcc l r, b t = b l + ∫ v in l..t, f v

lemma drift_continuous {b f : ℝ → ℂ} (db : Drift l r b f) (hf : IntervalIntegrable f volume l r) :
    ContinuousOn b (uIcc l r) :=
  (continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc)).congr db

theorem primitive_product (h : l ≤ r) (φ d b f : ℝ → ℂ) (hd : ∀ t, HasDerivAt φ (d t) t)
    (hc : Continuous d) (db : Drift l r b f) (hf : IntervalIntegrable f volume l r) :
    (∫ t in l..r, (d t * b t + φ t * f t)) = φ r * b r - φ l * b l := by
  have idd := hc.intervalIntegrable l r (μ := volume)
  have hi := hf.continuousOn_mul (g := φ) (fun t _ => (hd t).continuousAt.continuousWithinAt)
  have tri := triangle h φ d f hd hc hf
  simp only [sub_mul] at tri
  rw [intervalIntegral.integral_sub (hf.const_mul _) hi,intervalIntegral.integral_const_mul] at tri
  have bb : (∫ t in l..r, d t * b t) =
      (∫ t in l..r, (d t * b l + d t * ∫ v in l..t, f v)) :=
    intervalIntegral.integral_congr fun t ht => by rw [db t ht,mul_add]
  rw [intervalIntegral.integral_add (idd.mul_continuousOn (drift_continuous db hf)) hi,bb,
    intervalIntegral.integral_add (idd.mul_const _) (idd.mul_continuousOn
      (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc)),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) idd,tri,db r right_mem_uIcc]
  ring
#print axioms triangle
#print axioms drift_continuous
#print axioms primitive_product
theorem weak_moment (h : l ≤ r) (s : Finset J) (τ : J → ℝ) (a : J → ℂ) (b f : ℝ → ℂ)
    (times : ∀ j ∈ s, τ j ∈ Ioc l r)
    (db : Drift l r b f) (hf : IntervalIntegrable f volume l r)
    (φ d : ℝ → ℂ) (hd : ∀ t, HasDerivAt φ (d t) t) (hc : Continuous d) :
    IntervalIntegrable (fun t => d t * state s τ a b t + φ t * f t) volume l r ∧
    reading l r φ d (state s τ a b) f = ∑ j ∈ s, φ (τ j) * a j := by
  let ψ := fun j => (Ici (τ j)).indicator fun t => d t * a j
  let g := fun t => d t * b t + φ t * f t
  have hg : IntervalIntegrable g volume l r :=
    ((hc.intervalIntegrable l r).mul_continuousOn (drift_continuous db hf)).add
        (hf.continuousOn_mul (fun t _ => (hd t).continuousAt.continuousWithinAt))
  have base : (∫ t in l..r, g t) = φ r * b r - φ l * b l :=
    primitive_product h φ d b f hd hc db hf
  have step := fun j hj => step_integral φ d hd hc (times j hj) (a j)
  have integr (j : J) (hj : j ∈ s) : IntervalIntegrable (ψ j) volume l r := (step j hj).1
  have hsum : IntervalIntegrable (fun t => ∑ j ∈ s, ψ j t) volume l r := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s integr
  have decomp (t : ℝ) : d t * state s τ a b t + φ t * f t = g t + ∑ j ∈ s, ψ j t := by
    unfold state g
    rw [mul_add,add_right_comm,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    simp [ψ,Set.indicator,mul_ite]
  have left : state s τ a b l = b l := by
    unfold state
    rw [sum_eq_zero (fun j hj => if_neg (times j hj).1.not_ge),add_zero]
  have right : state s τ a b r = b r + ∑ j ∈ s, a j := by
    unfold state
    exact congrArg _ (sum_congr rfl fun j hj => if_pos (times j hj).2)
  constructor
  · simp_rw [decomp]
    exact hg.add hsum
  unfold reading
  simp_rw [decomp,left,right]
  rw [intervalIntegral.integral_add hg hsum,base,intervalIntegral.integral_finset_sum integr,
      sum_congr rfl (fun j hj => show (∫ t in l..r, ψ j t) = (φ r - φ (τ j)) * a j from
        (step j hj).2)]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  ring

def node (l r t : ℝ) := Complex.exp ((↑((l-t)/(r-l)) : ℂ)*(2 * Real.pi * Complex.I))

theorem node_injective (h : l < r) : Set.InjOn (node l r) (Ioc l r) := by
  intro x hx y hy eq
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  rw [← add_mul] at hn
  have nz : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have val := mul_right_cancel₀ nz hn
  have re : (l-x)/(r-l) = (l-y)/(r-l) + (n:ℝ) := by
    exact_mod_cast val
  have hr := sub_pos.mpr h
  have u : -1 ≤ (l-x)/(r-l) := (le_div_iff₀ hr).mpr (by linarith [hx.2])
  have v : -1 ≤ (l-y)/(r-l) := (le_div_iff₀ hr).mpr (by linarith [hy.2])
  have ux := div_neg_of_neg_of_pos (sub_neg.mpr hx.1) hr
  have vy := div_neg_of_neg_of_pos (sub_neg.mpr hy.1) hr
  have lo : -1 < n := by exact_mod_cast (show (-1:ℝ) < (n:ℝ) by linarith)
  have hi : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  have z : n = 0 := by omega
  rw [z,Int.cast_zero,add_zero,div_left_inj' hr.ne'] at re
  linarith

#print axioms step_integral
#print axioms weak_moment
#print axioms node_injective
end
end Sampling.Bins


open MeasureTheory Set Finset
namespace Sampling.Bins
noncomputable section
variable {J : Type*} {l r : ℝ}

def harmonic (l r : ℝ) (n : ℕ) (t : ℝ) : ℂ := node l r t ^ n
def velocity (l r : ℝ) (n : ℕ) : ℂ :=
  n * ((↑((-1:ℝ)/(r-l)) : ℂ) * (2 * Real.pi * Complex.I))

theorem harmonic_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (harmonic l r n) (harmonic l r n t * velocity l r n) t := by
  have base := (((hasDerivAt_id' t).const_sub l).div_const (r-l)).ofReal_comp
  have h := ((base.mul_const (2 * Real.pi * Complex.I)).const_mul (n:ℂ)).cexp
  simpa only [Complex.exp_nat_mul,harmonic,node,velocity] using h

def sample (l r : ℝ) (n : ℕ) (z f : ℝ → ℂ) : ℂ :=
  z r - z l - ∫ t in l..r,
    (harmonic l r n t * velocity l r n * z t + harmonic l r n t * f t)

theorem sample_sum (h : l < r) (s : Finset J) (τ : J → ℝ) (a : J → ℂ) (b f : ℝ → ℂ)
    (times : ∀ j ∈ s, τ j ∈ Ioc l r)
    (db : Drift l r b f) (hf : IntervalIntegrable f volume l r)
    (n : ℕ) :
    sample l r n (state s τ a b) f = ∑ j ∈ s, a j * node l r (τ j)^n := by
  have ht : Continuous (harmonic l r n) :=
    continuous_iff_continuousAt.mpr fun t => (harmonic_deriv n t).continuousAt
  have hm := weak_moment h.le s τ a b f times db hf (harmonic l r n)
    (fun t => harmonic l r n t * velocity l r n) (harmonic_deriv n) (ht.mul continuous_const)
  have start : harmonic l r n l = 1 := by simp [harmonic,node]
  have stop : harmonic l r n r = 1 := by
    have q : (l-r)/(r-l) = -1 := by rw [← neg_sub r l, neg_div, div_self (sub_ne_zero.mpr h.ne')]
    simp [harmonic,node,q,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  obtain ⟨_,hm⟩ := hm
  unfold reading at hm
  rw [start,stop,one_mul,one_mul] at hm
  exact hm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem residual_sample (h : l < r) (s : Finset J) (τ : J → ℝ) (a : J → ℂ) (b f e : ℝ → ℂ)
    (times : ∀ j ∈ s, τ j ∈ Ioc l r)
    (db : Drift l r b (fun t => f t + e t)) (hf : IntervalIntegrable f volume l r)
    (he : IntervalIntegrable e volume l r) (n : ℕ) :
    sample l r n (state s τ a b) f =
    (∑ j ∈ s, a j * node l r (τ j)^n) + ∫ t in l..r, harmonic l r n t * e t := by
  have ht : Continuous (harmonic l r n) :=
    continuous_iff_continuousAt.mpr fun t => (harmonic_deriv n t).continuousAt
  have hi := (weak_moment h.le s τ a b (fun t => f t + e t) times db (hf.add he) (harmonic l r n)
    (fun t => harmonic l r n t * velocity l r n) (harmonic_deriv n) (ht.mul continuous_const)).1
  rw [← sample_sum h s τ a b (fun t => f t + e t) times db (hf.add he)]
  unfold sample
  have assoc (u v w : ℂ) : u - v + w = u - (v - w) := by abel
  rw [assoc, ← intervalIntegral.integral_sub hi (he.continuousOn_mul ht.continuousOn)]
  simp only [mul_add,← add_assoc,add_sub_cancel_right]

theorem harmonic_zero (h : l < r) (n : ℕ) :
    (∫ t in l..r, harmonic l r (n+1) t) = 0 := by
  have ht : Continuous (harmonic l r (n+1)) :=
    continuous_iff_continuousAt.mpr fun t => (harmonic_deriv (n+1) t).continuousAt
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc l r) => harmonic_deriv (l := l) (r := r) (n+1) t)
    ((ht.mul continuous_const).intervalIntegrable l r (μ := volume))
  have q : (l-r)/(r-l) = -1 := by rw [← neg_sub r l, neg_div, div_self (sub_ne_zero.mpr h.ne')]
  have nz : velocity l r (n+1) ≠ 0 := by
    unfold velocity
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne')))
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero))
  rw [intervalIntegral.integral_mul_const] at deriv
  apply (mul_eq_zero.mp _).resolve_right nz
  exact deriv.trans (by simp [harmonic,node,q,Complex.exp_neg,Complex.exp_two_pi_mul_I])

theorem constant_sample (h : l < r) (s : Finset J) (τ : J → ℝ) (a : J → ℂ) (b f : ℝ → ℂ)
    (c : ℂ) (times : ∀ j ∈ s, τ j ∈ Ioc l r) (db : Drift l r b (fun t => f t + c))
    (hf : IntervalIntegrable f volume l r) (n : ℕ) :
    sample l r (n+1) (state s τ a b) f = ∑ j ∈ s, a j * node l r (τ j)^(n+1) := by
  rw [residual_sample h s τ a b f (fun _ => c) times db hf intervalIntegrable_const,
    intervalIntegral.integral_mul_const,harmonic_zero h,zero_mul,add_zero]
#print axioms residual_sample
#print axioms harmonic_zero
#print axioms constant_sample


theorem from_observations [DecidableEq J] (h : l < r) (s : Finset J) (τ : J → ℝ)
    (times : ∀ j ∈ s, τ j ∈ Ioc l r) (inj : Set.InjOn τ (s : Set J))
    (a a' : J → ℂ) (b f b' f' : ℝ → ℂ) (c c' : ℂ)
    (db : Drift l r b (fun t => f t + c)) (hf : IntervalIntegrable f volume l r)
    (db' : Drift l r b' (fun t => f' t + c')) (hf' : IntervalIntegrable f' volume l r)
    (same : ∀ n < s.card, sample l r (n+1) (state s τ a b) f =
      sample l r (n+1) (state s τ a' b') f') :
    ∀ j ∈ s, a j = a' j := by
  let z := fun j => node l r (τ j)
  have hz : Set.InjOn z (s : Set J) := fun _ hi _ hj eq =>
    inj hi hj (node_injective h (times _ hi) (times _ hj) eq)
  have ex := moment_uniqueness s z hz (fun j => a j * z j) (fun j => a' j * z j)
    (by
      intro n hn
      have he := same n hn
      rw [constant_sample h s τ a b f c times db hf,constant_sample h s τ a' b' f' c' times db' hf'] at he
      simpa only [z,pow_succ',mul_assoc] using he)
  intro j hj
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (ex j hj)
#print axioms harmonic_deriv
#print axioms sample_sum
#print axioms from_observations
end
end Sampling.Bins
end ExtensionWeakFull

/-! ## BohrAll -/
section ExtensionBohrAll
open scoped BoundedContinuousFunction NNReal
open Filter Topology
namespace Sampling.Bohr
noncomputable section
variable {H W Y : Type*} [NormedAddCommGroup H] [NormedAddCommGroup W] [NormedAddCommGroup Y]
def tr (i : ℤ) (x : ℤ →ᵇ H) : ℤ →ᵇ H := x.compContinuous ⟨fun t => t+i,continuous_add_right _⟩

lemma transfer (R : (ℤ →ᵇ W) → (ℤ →ᵇ H)) {K : ℝ} (hk : 0 ≤ K)
    (equiv : ∀ i p, R (tr i p) = tr i (R p))
    (lip : ∀ p q, dist (R p) (R q) ≤ K * dist p q) (p : ℤ →ᵇ W) (hp : TranslateNet p) :
    TranslateNet (R p) := by
  intro ε he
  obtain ⟨m,c,hc⟩ := hp (ε/(K+1)) (by positivity)
  refine ⟨m,c,fun i j hij t => ?_⟩
  have db : dist (tr i p) (tr j p) ≤ ε/(K+1) :=
    BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr (hc i j hij)
  have lim := lip (tr i p) (tr j p)
  rw [equiv,equiv] at lim
  have le := (le_div_iff₀ (by positivity : 0 < K+1)).mp db
  have good : 0 ≤ dist (tr i p) (tr j p) := dist_nonneg
  exact ((BoundedContinuousFunction.dist_coe_le_dist t).trans lim).trans (by linarith)


variable [CompleteSpace H]

theorem solve (A : (ℤ →ᵇ W) → (ℤ →ᵇ H) → (ℤ →ᵇ H)) {r : ℝ≥0} {K : ℝ}
    (hr : r < 1) (hk : 0 ≤ K)
    (small : ∀ p, LipschitzWith r (A p))
    (param : ∀ p q x, dist (A p x) (A q x) ≤ K * dist p q)
    (equiv : ∀ i p x, A (tr i p) (tr i x) = tr i (A p x)) :
    ∃ R : (ℤ →ᵇ W) → (ℤ →ᵇ H),
    (∀ p, A p (R p) = R p) ∧ (∀ p x, A p x = x → x = R p) ∧
    (∀ p q, dist (R p) (R q) ≤ K / (1-(r:ℝ)) * dist p q) ∧
    (∀ i p, R (tr i p) = tr i (R p)) ∧
    (∀ p : ℤ →ᵇ W, TranslateNet p → TranslateNet (R p)) ∧
    ∀ p x, Tendsto (fun n : ℕ => (A p)^[n] x) atTop (𝓝 (R p)) := by
  have h (p) : ContractingWith r (A p) := ⟨hr,small p⟩
  let R := fun p => ContractingWith.fixedPoint (A p) (h p)
  have fx (p) : A p (R p) = R p := (h p).fixedPoint_isFixedPt
  have eq (i p) : R (tr i p) = tr i (R p) := by
    symm
    apply (h (tr i p)).fixedPoint_unique
    change A (tr i p) (tr i (R p)) = _
    rw [equiv,fx]
  have ls (p q) : dist (R p) (R q) ≤ K / (1-(r:ℝ)) * dist p q := by
    rw [div_mul_eq_mul_div]
    exact (h p).dist_fixedPoint_fixedPoint_of_dist_le' (A q) (fx p) (fx q) (param p q)
  have rr : (r:ℝ) < 1 := hr
  exact ⟨R,fx,fun p x hx => (h p).fixedPoint_unique hx,ls,eq,
    transfer R (div_nonneg hk (sub_nonneg.mpr rr.le)) eq ls,fun p x => (h p).tendsto_iterate_fixedPoint x⟩

variable [NormedSpace ℝ H] [NormedSpace ℝ W] [NormedSpace ℝ Y]
variable {r : ℝ≥0} {F : H → H} (hf : LipschitzWith r F) (B : W →L[ℝ] H)
def step (hf : LipschitzWith r F) (B : W →L[ℝ] H) (p : ℤ →ᵇ W) (x : ℤ →ᵇ H) : ℤ →ᵇ H :=
  tr (-1) (x.comp F hf + B.compLeftContinuousBounded ℤ p)

theorem response (hr : r < 1) :
    ∃ R : (ℤ →ᵇ W) → (ℤ →ᵇ H),
    (∀ p, step hf B p (R p) = R p) ∧
    (∀ p x, step hf B p x = x → x = R p) ∧
    (∀ p q, dist (R p) (R q) ≤ ‖B‖ / (1-(r:ℝ)) * dist p q) ∧
    (∀ i p, R (tr i p) = tr i (R p)) ∧
    (∀ p : ℤ →ᵇ W, TranslateNet p → TranslateNet (R p)) ∧
    ∀ p x, Tendsto (fun n : ℕ => (step hf B p)^[n] x) atTop (𝓝 (R p)) := by
  apply solve (step hf B) hr (norm_nonneg _)
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro u v
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (F (u (t + -1)) + B (p (t + -1))) (F (v (t + -1)) + B (p (t + -1))) ≤ _
    rw [dist_add_right]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (BoundedContinuousFunction.dist_coe_le_dist _) r.coe_nonneg)
  · intro p q x
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (F (x (t + -1)) + B (p (t + -1))) (F (x (t + -1)) + B (q (t + -1))) ≤ _
    rw [dist_add_left,dist_eq_norm,← map_sub]
    refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  intro i p x
  ext t
  change F (x (t + -1 + i)) + B (p (t + -1 + i)) = F (x (t+i + -1)) + B (p (t+i + -1))
  rw [add_right_comm]

#print axioms transfer
#print axioms solve
#print axioms response
end
end Sampling.Bohr



open scoped BoundedContinuousFunction NNReal
open Filter Topology
namespace Sampling.Bohr
noncomputable section
variable {H W Y : Type*} [NormedAddCommGroup H] [NormedAddCommGroup W] [NormedAddCommGroup Y]
  [NormedSpace ℝ H] [NormedSpace ℝ W] [NormedSpace ℝ Y]
  {r : ℝ≥0} {F : H → H} (hf : LipschitzWith r F) (B : W →L[ℝ] H)
  (C : H →L[ℝ] Y) (L : Y →L[ℝ] W)

def feedback (hf : LipschitzWith r F) (C : H →L[ℝ] Y) (L : Y →L[ℝ] W)
    (R : (ℤ →ᵇ W) → (ℤ →ᵇ H)) (d : ℤ →ᵇ Y) (v : ℤ →ᵇ W) : ℤ →ᵇ W :=
  L.compLeftContinuousBounded ℤ
    (tr 1 d - C.compLeftContinuousBounded ℤ ((R v).comp F hf))

lemma map_dist {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (A : E →L[ℝ] G) (x y : E) :
    dist (A x) (A y) ≤ ‖A‖ * dist x y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact A.le_opNorm _

theorem bohr_decoder [CompleteSpace H] [CompleteSpace W] (hr : r < 1)
    (left : ∀ w, L (C (B w)) = w)
    (q : ℝ≥0) (hq : q < 1)
    (small : ‖L‖ * ‖C‖ * (r:ℝ) * ‖B‖ / (1-(r:ℝ)) ≤ (q:ℝ)) :
    ∃ (R : (ℤ →ᵇ W) → (ℤ →ᵇ H)) (D : (ℤ →ᵇ Y) → (ℤ →ᵇ W)),
    (∀ p t, R p (t+1) = F (R p t) + B (p t)) ∧
    (∀ p : ℤ →ᵇ W, TranslateNet p → TranslateNet (R p)) ∧
    (∀ d : ℤ →ᵇ Y, TranslateNet d → TranslateNet (D d)) ∧
    (∀ p, D (C.compLeftContinuousBounded ℤ (R p)) = p) ∧
    (∀ d e, dist (D d) (D e) ≤ ‖L‖ / (1-(q:ℝ)) * dist d e) ∧
    ∀ d v, Tendsto (fun n : ℕ => (feedback hf C L R d)^[n] v) atTop (𝓝 (D d)) := by
  obtain ⟨R,fx,_,ls,eq,ap,_⟩ := response hf B hr
  have recu (p : ℤ →ᵇ W) (t : ℤ) : R p (t+1) = F (R p t) + B (p t) := by
    have hh := DFunLike.congr_fun (fx p).symm (t+1)
    change R p (t+1) = F (R p (t+1 + -1)) + B (p (t+1 + -1)) at hh
    simpa using hh
  let A := feedback hf C L R
  have lip (d) : LipschitzWith q (A d) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (L (d (t+1) - C (F (R u t)))) (L (d (t+1) - C (F (R v t)))) ≤ _
    apply (map_dist L _ _).trans
    rw [dist_sub_left]
    calc
      _ ≤ ‖L‖ * (‖C‖ * dist (F (R u t)) (F (R v t))) :=
        mul_le_mul_of_nonneg_left (map_dist C _ _) (norm_nonneg _)
      _ ≤ ‖L‖ * (‖C‖ * ((r:ℝ) * (‖B‖/(1-(r:ℝ)) * dist u v))) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          ((BoundedContinuousFunction.dist_coe_le_dist _).trans (ls u v)) r.coe_nonneg)
      _ = ‖L‖ * ‖C‖ * (r:ℝ) * ‖B‖ / (1-(r:ℝ)) * dist u v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small dist_nonneg
  have par (d e v) : dist (A d v) (A e v) ≤ ‖L‖ * dist d e := by
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro t
    change dist (L (d (t+1) - C (F (R v t)))) (L (e (t+1) - C (F (R v t)))) ≤ _
    apply (map_dist L _ _).trans
    rw [dist_sub_right]
    exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _) (norm_nonneg _)
  have equiv (i d v) : A (tr i d) (tr i v) = tr i (A d v) := by
    unfold A feedback
    rw [eq]
    ext t
    change L (d (t+1+i) - C (F (R v (t+i)))) = L (d (t+i+1) - C (F (R v (t+i))))
    rw [add_right_comm]
  obtain ⟨D,_,uni,ld,_,ad,lim⟩ := solve A hq (norm_nonneg _) lip par equiv
  refine ⟨R,D,recu,ap,ad,fun p => ?_,ld,lim⟩
  symm
  apply uni
  ext t
  change L (C (R p (t+1)) - C (F (R p t))) = p t
  rw [recu,map_add,add_sub_cancel_left,left]

include hf in
theorem attraction (hr : r < 1) (p : ℤ → W) (z : ℤ → H)
    (sol : ∀ t, z (t+1) = F (z t) + B (p t)) (x : ℕ → H) (e : ℕ → W)
    (he : Tendsto e atTop (𝓝 0))
    (evol : ∀ n, x (n+1) = F (x n) + B (p n + e n)) :
    Tendsto (fun n : ℕ => dist (x n) (z n)) atTop (𝓝 0) := by
  apply decaying_input _ (fun n => ‖B (e n)‖) r.coe_nonneg hr (fun _ => dist_nonneg)
  · intro n
    rw [evol,Nat.cast_add,Nat.cast_one,sol,map_add,← add_assoc]
    apply (dist_triangle _ (F (x n) + B (p n)) _).trans
    rw [dist_add_right,dist_self_add_left,add_comm]
    exact add_le_add (hf.dist_le_mul _ _) le_rfl
  simpa using (B.continuous.continuousAt.tendsto.comp he).norm
#print axioms map_dist
#print axioms bohr_decoder
#print axioms attraction
end
end Sampling.Bohr
end ExtensionBohrAll

/-! ## Partition -/
section ExtensionPartition
open Finset
namespace Sampling
noncomputable section
variable {X W I : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] [DecidableEq I]
    (M : X →ₗ[ℝ] (I → ℝ)) (P : X →ₗ[ℝ] W)
def partEnergy (S : Finset I) (x : X) := ∑ i, if i ∈ S then (M x i)^2 else 0
def partValues (S : Finset I) := {r : ℝ | ∃ x, ‖P x‖ = 1 ∧ r = partEnergy M S x}
def partFloor (S : Finset I) := sInf (partValues M P S)

lemma part_pos (S : Finset I) (x : X) : 0 ≤ partEnergy M S x := by
  apply sum_nonneg
  intro i _
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma unit_exists (hp : P ≠ 0) : ∃ x, ‖P x‖ = 1 := by
  have ex : ∃ x, P x ≠ 0 := by
    by_contra! no
    exact hp (LinearMap.ext fun x => no x)
  obtain ⟨x,hx⟩ := ex
  exact ⟨‖P x‖⁻¹ • x,by simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

lemma part_nonempty (hp : P ≠ 0) (S : Finset I) : (partValues M P S).Nonempty := by
  obtain ⟨x,hx⟩ := unit_exists P hp
  exact ⟨_,x,hx,rfl⟩

theorem part_strict (hp : P ≠ 0) (S : Finset I)
    (ker : ∀ x, (∀ i ∈ S, M x i = 0) → P x = 0) : 0 < partFloor M P S := by
  let T : X →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i => (LinearMap.proj (R := ℝ) i.val).comp M
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let D := (P.comp g).toContinuousLinearMap
  have eq (x : X) : D (T.rangeRestrict x) = P x := by
    have rg : T.rangeRestrict (g (T.rangeRestrict x)) = T.rangeRestrict x :=
      DFunLike.congr_fun hg _
    have hm : T (g (T.rangeRestrict x)) = T x := congrArg Subtype.val rg
    have hx : P (g (T.rangeRestrict x) - x) = 0 := ker _ fun i hi => by
      rw [map_sub,Pi.sub_apply]
      exact sub_eq_zero.mpr (congrFun hm ⟨i,hi⟩)
    rw [map_sub] at hx
    exact sub_eq_zero.mp hx
  have norm (x : X) : ‖T.rangeRestrict x‖^2 ≤ partEnergy M S x := by
    have hn := part_pos M S x
    have le : ‖T x‖ ≤ Real.sqrt (partEnergy M S x) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      change ‖M x i.val‖ ≤ _
      rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt hn]
      have bd : (if i.val ∈ S then (M x i.val)^2 else 0) ≤ partEnergy M S x :=
        single_le_sum (f := fun j => if j ∈ S then (M x j)^2 else 0)
          (fun _ _ => by dsimp only; split; exact sq_nonneg _; exact le_rfl) (mem_univ i.val)
      simpa [i.property] using bd
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt hn)
  have dp : 0 < (‖D‖ + 1)^2 := by positivity
  apply lt_of_lt_of_le (one_div_pos.mpr dp)
  apply le_csInf (part_nonempty M P hp S)
  rintro _ ⟨x,hx,rfl⟩
  rw [div_le_iff₀ dp,mul_comm]
  have lo := D.le_opNorm (T.rangeRestrict x)
  rw [eq,hx] at lo
  have sq := pow_le_pow_left₀ zero_le_one lo 2
  rw [one_pow,mul_pow] at sq
  exact sq.trans (mul_le_mul (by nlinarith [norm_nonneg D]) (norm x) (sq_nonneg _) dp.le)

theorem partition_optimum (hp : P ≠ 0) :
    ∃ S : Finset I,
    (∀ F, partFloor M P S + partFloor M P Sᶜ ≤ partFloor M P F + partFloor M P Fᶜ) ∧
    IsGreatest {A : ℝ | ∀ x y, A * min (‖P (x-y)‖^2) (‖P (x+y)‖^2) ≤
      ∑ i, (|M x i| - |M y i|)^2} (partFloor M P S + partFloor M P Sᶜ) ∧
    (0 < partFloor M P S + partFloor M P Sᶜ ↔
      ∀ x y, (∀ i, |M x i| = |M y i|) → P x = P y ∨ P x = -P y) := by
  let f := fun F => partFloor M P F + partFloor M P Fᶜ
  obtain ⟨S,_,best⟩ := exists_min_image (univ : Finset (Finset I)) f univ_nonempty
  have split (F : Finset I) (u v : X) :
      (∑ i, if i ∈ F then (M u i)^2 else (M v i)^2) = partEnergy M F u + partEnergy M Fᶜ v := by
    unfold partEnergy
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi]
  have low (F : Finset I) : 0 ∈ lowerBounds (partValues M P F) := by
    rintro _ ⟨x,_,rfl⟩
    exact part_pos M F x
  have ok := (normalized_phase_iff M P (f S)).mpr (by
    intro u v hu hv F
    rw [split]
    exact (best F (mem_univ _)).trans (add_le_add (csInf_le ⟨0,low F⟩ ⟨u,hu,rfl⟩)
      (csInf_le ⟨0,low Fᶜ⟩ ⟨v,hv,rfl⟩)))
  refine ⟨S,fun F => best F (mem_univ _),⟨ok,?_⟩,?_⟩
  · intro A ha
    have h := (normalized_phase_iff M P A).mp ha
    rw [← sub_le_iff_le_add]
    apply le_csInf (part_nonempty M P hp S)
    rintro _ ⟨u,hu,rfl⟩
    rw [sub_le_comm]
    apply le_csInf (part_nonempty M P hp Sᶜ)
    rintro _ ⟨v,hv,rfl⟩
    rw [sub_le_iff_le_add,add_comm,← split]
    exact h u v hu hv S
  constructor
  · intro h x y he
    have bd := ok x y
    simp only [he,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at bd
    by_contra! bad
    have a : P (x-y) ≠ 0 := by rw [map_sub];exact sub_ne_zero.mpr bad.1
    have b : P (x+y) ≠ 0 := by rw [map_add];exact fun e => bad.2 (eq_neg_of_add_eq_zero_left e)
    exact (mul_pos h (lt_min (pow_pos (norm_pos_iff.mpr a) 2) (pow_pos (norm_pos_iff.mpr b) 2))).not_ge bd
  intro eq
  have nn (F : Finset I) : 0 ≤ partFloor M P F := le_csInf (part_nonempty M P hp F) (low F)
  rcases (target_phase_iff M P).mp eq (S : Set I) with h|h
  · exact add_pos_of_pos_of_nonneg (part_strict M P hp S h) (nn _)
  exact add_pos_of_nonneg_of_pos (nn _) (part_strict M P hp Sᶜ fun x hx =>
    h x fun i hi => hx i (mem_compl.mpr hi))
#print axioms part_pos
#print axioms unit_exists
#print axioms part_nonempty
#print axioms part_strict
#print axioms partition_optimum
end
end Sampling
end ExtensionPartition

/-! ## Unknown -/
section ExtensionUnknown
namespace Sampling.ComplexFlow
open Set
open scoped NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem single_unknown {T : Evolution X} (h : IsFlow T)
    (C : X →L[ℂ] Y) (x : X) (A : Set ℝ≥0) (ha : Dense A) :
    (∀ (U : Evolution X) (z : X), IsFlow U →
      (∀ t ∈ A, C (U t z) = C (T t x)) →
      z = x ∧ U = T ∧ graphOn U A = graphOn T Set.univ) ↔
    Function.Injective C ∧ Dense (Submodule.span ℂ (orbitsOf T {x}) : Set X) := by
  constructor
  · intro uni
    obtain ⟨reach,obs,which⟩ := (calibrated_iff h C {x} A ha).mp
      (fun U hu same => (uni U x hu (fun t ht => same t ht x rfl)).2)
    refine ⟨?_,reach⟩
    rcases which with tot|inj
    · have span (z : X) : ∃ c : ℂ, c • x = z := by
        have cl : IsClosed (Submodule.span ℂ {x} : Set X) :=
          (Submodule.span ℂ {x}).closed_of_finiteDimensional
        exact Submodule.mem_span_singleton.mp (by simpa only [cl.closure_eq] using tot z)
      intro u v eq
      apply sub_eq_zero.mp
      by_cases k : C x = 0
      · apply obs
        intro t
        obtain ⟨c,hc⟩ := span (T t (u-v))
        rw [← hc,map_smul,k,smul_zero]
      obtain ⟨c,hc⟩ := span (u-v)
      have m : c • C x = 0 := by rw [← map_smul,hc,map_sub,eq,sub_self]
      rw [← hc,(smul_eq_zero.mp m).resolve_right k,zero_smul]
    exact inj
  rintro ⟨inj,reach⟩ U z hu same
  have eq := congrFun (Continuous.ext_on ha (C.continuous.comp (hu.orbit z))
    (C.continuous.comp (h.orbit x)) same) 0
  change C (U 0 z) = C (T 0 x) at eq
  rw [hu.init,h.init] at eq
  obtain rfl := inj eq
  refine ⟨rfl,(calibrated_iff h C {z} A ha).mpr ⟨reach,?_,.inr inj⟩ U hu ?_⟩
  · intro w hw
    apply inj
    simpa [h.init] using hw 0
  intro t ht d hd
  rw [Set.mem_singleton_iff] at hd
  subst d
  exact same t ht
#print axioms single_unknown
end Sampling.ComplexFlow
end ExtensionUnknown

/-! ## Generic -/
section ExtensionGeneric
open Polynomial Module
namespace Sampling
noncomputable section
variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ H) (C : H →ₗ[ℂ] V)

def exceptionSpace (q : ℂ[X]) : Submodule ℂ H where
  carrier := {x | ∀ p : ℂ[X], C (aeval A p (aeval A q x)) = 0}
  zero_mem' := by intro p; simp
  add_mem' := by intro x y hx hy p; rw [map_add,map_add,map_add,hx,hy,zero_add]
  smul_mem' := by intro r x hx p; rw [map_smul,map_smul,map_smul,hx,smul_zero]

variable [FiniteDimensional ℂ H]

theorem generic_probe :
    ∃ S : Finset ℂ[X], (∀ q ∈ S, exceptionSpace A C q ≠ ⊤) ∧
    (∀ x, visiblePoly A C {x} ≠ visiblePoly A C Set.univ ↔
      ∃ q ∈ S, x ∈ exceptionSpace A C q) ∧
    ∃ x, visiblePoly A C {x} = visiblePoly A C Set.univ := by
  classical
  let p := visiblePoly A C Set.univ
  have hp : p.Monic := (visible_size A C _).1
  let f := fun s : Multiset ℂ => (s.map fun z => X - Polynomial.C z).prod
  let S := (p.roots.powerset.toFinset.image f).filter (fun q => ¬ p ∣ q)
  have proper (q : ℂ[X]) (hq : q ∈ S) : exceptionSpace A C q ≠ ⊤ := by
    intro h
    apply (Finset.mem_filter.mp hq).2
    apply (visible_dvd_iff A C _ _).mpr
    intro x _
    exact (show x ∈ exceptionSpace A C q from h.symm ▸ Submodule.mem_top)
  have iff' (x : H) : visiblePoly A C {x} ≠ p ↔ ∃ q ∈ S, x ∈ exceptionSpace A C q := by
    let a := visiblePoly A C {x}
    have ha : a.Monic := (visible_size A C _).1
    have d : a ∣ p := (altered_chain A C _).1
    constructor
    · intro ne
      refine ⟨a, Finset.mem_filter.mpr ⟨?_,fun e => ne (eq_of_monic_of_dvd_of_natDegree_le hp ha e
        (natDegree_le_of_dvd d hp.ne_zero))⟩,?_⟩
      · exact Finset.mem_image.mpr ⟨a.roots, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
          (roots.le_of_dvd hp.ne_zero d)), ((IsAlgClosed.splits a).eq_prod_roots_of_monic ha).symm⟩
      · exact (visible_dvd_iff A C {x} a).mp (dvd_refl _) x rfl
    rintro ⟨q,hq,hx⟩ e
    apply (Finset.mem_filter.mp hq).2
    rw [← e,visible_dvd_iff]
    rintro y (rfl : y = x)
    exact hx
  refine ⟨S,proper,iff',?_⟩
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun q : S => exceptionSpace A C q.val) (fun q => proper _ q.property)
  refine ⟨x,Classical.byContradiction fun h => ?_⟩
  obtain ⟨q,hq,m⟩ := (iff' x).mp h
  exact hx ⟨q,hq⟩ m

#print axioms generic_probe
end
end Sampling
end ExtensionGeneric

/-! ## Jordan -/
section ExtensionJordan
open Polynomial Module
namespace Sampling
noncomputable section
variable {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ H] (A : Module.End ℂ H) (C : H →ₗ[ℂ] V)

theorem shifted_tail (z : ℂ) (x : H) (k : ℕ) :
    (∀ q : ℂ[X], C (aeval A q (((A - algebraMap ℂ (Module.End ℂ H) z)^k) x)) = 0) ↔
    ∀ j ≥ k, C (((A - algebraMap ℂ (Module.End ℂ H) z)^j) x) = 0 := by
  let N := A - algebraMap ℂ (Module.End ℂ H) z
  constructor
  · intro hyp j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm,pow_add,Module.End.mul_apply]
    have val : aeval A ((X-Polynomial.C z)^n) = (A - algebraMap ℂ (Module.End ℂ H) z)^n := by
      rw [map_pow,map_sub,aeval_X,aeval_C]
    rw [← val]
    exact hyp _
  intro tail
  rw [krylov_test A C (r := finrank ℂ H) le_rfl]
  have all (n : ℕ) : ∀ j ≥ k, C ((A^n) ((N^j) x)) = 0 := by
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_apply] using tail
    | succ n ih =>
      intro j hj
      have e : A ((N^j) x) = (N^(j+1)) x + z • ((N^j) x) := by
        rw [pow_succ', Module.End.mul_apply]
        simp [N,LinearMap.sub_apply,Module.algebraMap_end_apply]
      rw [pow_succ,Module.End.mul_apply,e,map_add,map_smul,map_add,map_smul,
        ih (j+1) (by omega),ih j hj,smul_zero,zero_add]
  exact fun n _ => all n k le_rfl

/-- The primary projector and the exact order test, for any family of probes. -/
theorem jordan_orders (z : ℂ) :
    ∃ P : Module.End ℂ H, P * P = P ∧ Commute P A ∧
      (∀ D : Set H, ∀ k : ℕ, (visiblePoly A C D).rootMultiplicity z ≤ k ↔
        ∀ x ∈ D, ∀ j ≥ k, C (((A - algebraMap ℂ (Module.End ℂ H) z)^j) (P x)) = 0) ∧
      (∀ k : ℕ, (visiblePoly A C Set.univ).rootMultiplicity z ≤ k ↔
        ∀ x, C (((A - algebraMap ℂ (Module.End ℂ H) z)^k) (P x)) = 0) ∧
      (∀ x, ((A - algebraMap ℂ (Module.End ℂ H) z)^A.charpoly.rootMultiplicity z) (P x) = 0) ∧
      ∀ x, ((A - algebraMap ℂ (Module.End ℂ H) z)^A.charpoly.rootMultiplicity z) x = 0 → P x = x := by
  let L := X - Polynomial.C z
  let m := A.charpoly.rootMultiplicity z
  obtain ⟨q,hq,nd⟩ := A.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly_monic.ne_zero z
  have cp : IsCoprime (L^m) q := ((irreducible_X_sub_C z).isCoprime_or_dvd q).resolve_right nd |>.pow_left
  obtain ⟨u,v,bez⟩ := cp
  let e := v*q
  let P := aeval A e
  have hq' : A.charpoly = q*L^m := hq.trans (mul_comm _ _)
  have ann : L^m*e = v*A.charpoly := by rw [hq']; unfold e; ring
  have kill : aeval A (L^m) * P = 0 := by
    unfold P
    rw [← map_mul,ann,map_mul,LinearMap.aeval_self_charpoly,mul_zero]
  have bz : aeval A u * aeval A (L^m) + P = 1 := by
    rw [← map_mul,show P = aeval A (v*q) from rfl,← map_add,bez,map_one]
  have eval (n : ℕ) : aeval A (L^n) = (A - algebraMap ℂ (Module.End ℂ H) z)^n := by
    simp only [L,map_pow,map_sub,aeval_X,aeval_C]
  have ord (D : Set H) (k : ℕ) : (visiblePoly A C D).rootMultiplicity z ≤ k ↔
      visiblePoly A C D ∣ L^k * e := by
    obtain ⟨a,b,c⟩ := altered_chain A C D
    have d := (a.trans b).trans c
    rw [← strip_primary z d A.charpoly_monic.ne_zero hq' k]
    constructor
    · intro g
      have eq : L^k * e = v * (q*L^k) := by unfold e;ring
      rw [eq]
      exact dvd_mul_of_dvd_right g _
    intro g
    have eq : q*L^k = (u*L^k)*A.charpoly + q*(L^k*e) := by
      calc
        _ = q*L^k*(u*L^m + v*q) := by rw [bez,mul_one]
        _ = _ := by rw [hq'];unfold e;ring
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right g _)
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · have aux := congrArg (fun t : Module.End ℂ H => t*P) bz
    simpa only [add_mul,mul_assoc,kill,mul_zero,zero_add,one_mul] using aux
  · change aeval A e * A = A * aeval A e
    calc
      _ = aeval A (e * X) := by rw [map_mul (aeval A) e X,aeval_X]
      _ = _ := by rw [mul_comm e X,map_mul (aeval A) X e,aeval_X]
  · intro D k
    rw [ord,visible_dvd_iff,map_mul,eval]
    exact forall_congr' fun x => forall_congr' fun _ => shifted_tail A C z (P x) k
  · intro k
    rw [ord,sensor_dvd_iff,map_mul,eval]
    rfl
  · intro x
    rw [← eval m,← Module.End.mul_apply,kill,LinearMap.zero_apply]
  intro x hx
  rw [← eval m] at hx
  have t := DFunLike.congr_fun bz x
  simpa only [LinearMap.add_apply,Module.End.mul_apply,hx,map_zero,zero_add,Module.End.one_apply] using t
#print axioms shifted_tail
#print axioms jordan_orders
end
end Sampling
end ExtensionJordan

/-! ## Hankel -/
section ExtensionHankel
namespace Sampling.Hankel
open Module
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ℝ → Module.End ℂ H) (C : H →ₗ[ℂ] V)
    (h k : ℝ) (r : ℕ) (x : H)
abbrev Index (r : ℕ) := Fin r × Fin r
def time (i : Index r) : ℝ := (i.1.val:ℝ)*h + (i.2.val:ℝ)*k
def columns : (Index r → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • T (time h k r i) x
  map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul]
def observe : H →ₗ[ℂ] (Index r → V) :=
  LinearMap.pi fun i => C.comp (T (time h k r i))
def matrix (t : ℝ) := (observe T C h k r).comp ((T t).comp (columns T h k r x))

omit [FiniteDimensional ℂ H] in
theorem entries (law : ∀ t s x, T (t+s) x = T t (T s x)) (t : ℝ)
    (c : Index r → ℂ) (i : Index r) :
    matrix T C h k r x t c i =
      ∑ j, c j • C (T (time h k r i + t + time h k r j) x) := by
  change C (T (time h k r i) (T t (∑ j, c j • T (time h k r j) x))) = _
  simp only [map_sum,map_smul,law]

theorem column_span (start : ∀ x, T 0 x = x) (law : ∀ t s x, T (t+s) x = T t (T s x))
    (ct : ∀ x, Continuous (fun t => T t x))
    (irr : Irrational (h/k)) (hr : finrank ℂ H ≤ r) (t : ℝ) :
    T t x ∈ LinearMap.range (columns T h k r x) := by
  let P := LinearMap.range (columns T h k r x)
  letI : IsClosed (P : Set H) := P.closed_of_finiteDimensional
  let q : H →L[ℂ] (H ⧸ P) := P.mkQ.mkContinuous 1
    (fun v => by rw [one_mul];exact Submodule.Quotient.norm_mk_le P v)
  have mem (w : H) : q w = 0 ↔ w ∈ P := Submodule.Quotient.mk_eq_zero P
  apply (mem _).mp
  apply finite_grid_zero T q.toLinearMap start law x (q.continuous.comp (ct x)) irr hr _ t
  intro n hn m hm
  apply (mem _).mpr
  let j : Index r := (⟨n,hn⟩,⟨m,hm⟩)
  refine ⟨fun i => if i = j then 1 else 0,?_⟩
  change (∑ i, (if i = j then (1:ℂ) else 0) • T (time h k r i) x) = T (time h k r j) x
  simp [ite_smul]

theorem shifts (start : ∀ x, T 0 x = x) (law : ∀ t s x, T (t+s) x = T t (T s x))
    (ct : ∀ x, Continuous (fun t => T t x))
    (irr : Irrational (h/k)) (hr : finrank ℂ H ≤ r) :
    let M := matrix T C h k r x
    ∃ R : ℝ → Module.End ℂ (LinearMap.range (M 0)),
      (∀ t c, (R t ((M 0).rangeRestrict c) : Index r → V) = M t c) ∧
      (∀ z, R 0 z = z) ∧ (∀ t s z, R (t+s) z = R t (R s z)) ∧
      ∀ t (B : Module.End ℂ (LinearMap.range (M 0))),
        (∀ c, (B ((M 0).rangeRestrict c) : Index r → V) = M t c) → B = R t := by
  let M := matrix T C h k r x
  let P := columns T h k r x
  let Q := observe T C h k r
  have zero (c) : M 0 c = Q (P c) := congrArg Q (start (P c))
  have expand (t : ℝ) (c : Index r → ℂ) : ∃ a, P a = T t (P c) := by
    change T t (P c) ∈ LinearMap.range P
    change T t (∑ i, c i • T (time h k r i) x) ∈ LinearMap.range P
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul,← law]
      exact Submodule.smul_mem _ _ (column_span T h k r x start law ct irr hr _)
  have rng (t : ℝ) (c) : M t c ∈ LinearMap.range (M 0) := by
    obtain ⟨a,ha⟩ := expand t c
    exact ⟨a,by rw [zero,ha];rfl⟩
  have extend (t : ℝ) (c) (hc : M 0 c = 0) : M t c = 0 := by
    have kill := finite_grid_zero T C start law (P c)
      (C.continuous_of_finiteDimensional.comp (ct _)) irr hr (by
        intro n hn m hm
        rw [zero] at hc
        exact congrFun hc (⟨n,hn⟩,⟨m,hm⟩))
    ext i
    change C (T (time h k r i) (T t (P c))) = 0
    rw [← law,kill]
  obtain ⟨g,hg⟩ := (M 0).rangeRestrict.exists_rightInverse_of_surjective
    (M 0).range_rangeRestrict
  let R := fun t => ((M t).codRestrict (LinearMap.range (M 0)) (rng t)).comp g
  have eq (t c) : (R t ((M 0).rangeRestrict c) : Index r → V) = M t c := by
    change M t (g ((M 0).rangeRestrict c)) = M t c
    rw [← sub_eq_zero,← map_sub]
    apply extend
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg ((M 0).rangeRestrict c))
  have onto : Function.Surjective (M 0).rangeRestrict :=
    LinearMap.range_eq_top.mp (M 0).range_rangeRestrict
  refine ⟨R,eq,?_,?_,?_⟩
  · intro z
    obtain ⟨c,rfl⟩ := onto z
    exact Subtype.ext (eq 0 c)
  · intro t s z
    obtain ⟨c,rfl⟩ := onto z
    obtain ⟨a,ha⟩ := expand s c
    have replace : R s ((M 0).rangeRestrict c) = (M 0).rangeRestrict a := by
      apply Subtype.ext
      rw [eq]
      change M s c = M 0 a
      rw [zero,ha]
      rfl
    rw [replace]
    apply Subtype.ext
    rw [eq,eq]
    change Q (T (t+s) (P c)) = Q (T t (P a))
    rw [law,ha]
  · intro t B hb
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := onto z
    exact Subtype.ext ((hb c).trans (eq t c).symm)
#print axioms entries
#print axioms column_span
#print axioms shifts
end
end Sampling.Hankel
end ExtensionHankel

/-! ## Decay -/
section ExtensionDecay
open Finset Real
namespace Sampling.Modes
lemma convex_exp (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Real.exp (p*a+(1-p)*b) ≤ p*Real.exp a + (1-p)*Real.exp b := by
  let m := p*a+(1-p)*b
  have side (x : ℝ) : (x - m + 1) * Real.exp m ≤ Real.exp x :=
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-m)) (Real.exp_pos m).le).trans_eq
      (by rw [← Real.exp_add,sub_add_cancel])
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (side a) hp)
    (mul_le_mul_of_nonneg_left (side b) (sub_nonneg.mpr hp')))
  exact le_of_eq (by unfold m;ring)

lemma interpolate {u v w : ℝ} (hv : 0 < v) (hu : 2*v ≤ u) (hw : 0 < w)
    {t : ℝ} (ht : 0 ≤ t) :
    let p := (u-2*v)/(2*(u-v))
    Real.sqrt (u*w) * Real.exp (-(u+w)*t) ≤ Real.exp (1/2) * Real.sqrt (w/v) *
      (p * (u * Real.exp (-2*u*t)) + (1-p) * (v * Real.exp (-2*v*t))) := by
  let p := (u-2*v)/(2*(u-v))
  have a : 0 < u := by linarith
  have b : 0 < u-v := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have hq : p ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(u-v))).mpr (by linarith)
  have link : (1/2-p)*(Real.log u - Real.log v) ≤ 1/2 := by
    have eq : 1/2-p = v / (2*(u-v)) := by
      unfold p
      field_simp
      ring
    rw [eq,← Real.log_div a.ne' hv.ne',div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*(u-v))]
    calc
      _ ≤ v * (u/v - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos a hv)) hv.le
      _ = _ := by field_simp
  have avg : p*(2*u*t)+(1-p)*(2*v*t)=u*t := by
    unfold p
    field_simp
    ring
  have ex := convex_exp (Real.log u + -2*u*t) (Real.log v + -2*v*t) p hp hq
  rw [Real.exp_add (Real.log u),Real.exp_log a,Real.exp_add (Real.log v),Real.exp_log hv] at ex
  apply le_trans _ (mul_le_mul_of_nonneg_left ex
    (show 0 ≤ Real.exp (1/2) * Real.sqrt (w/v) by positivity))
  rw [← Real.exp_log (Real.sqrt_pos.mpr (mul_pos a hw)),
    ← Real.exp_log (Real.sqrt_pos.mpr (div_pos hw hv)),← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Real.log_sqrt (mul_pos a hw).le,Real.log_sqrt (div_pos hw hv).le,
    Real.log_mul a.ne' hw.ne',Real.log_div hw.ne' hv.ne']
  linarith [mul_nonneg hw.le ht]

/-- Bounds the absolute Gram sum using just the energies at two observed scales. -/
theorem gram_decay {I : Type*} (S : Finset I) (t : I → ℝ) (pos : ∀ i ∈ S, 0 ≤ t i)
    {u v w D : ℝ} (hv : 0 < v) (hu : 2*v ≤ u) (hw : 0 < w)
    (a : ∑ i ∈ S, u * Real.exp (-2*u*t i) ≤ D)
    (b : ∑ i ∈ S, v * Real.exp (-2*v*t i) ≤ D) :
    ∑ i ∈ S, Real.sqrt (u*w) * Real.exp (-(u+w)*t i) ≤ Real.exp (1/2) * Real.sqrt (w/v) * D := by
  let p := (u-2*v)/(2*(u-v))
  have bb : 0 < u-v := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have hq : p ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(u-v))).mpr (by linarith)
  apply le_trans (sum_le_sum fun i hi => interpolate hv hu hw (pos i hi))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [← Finset.mul_sum] using (add_le_add (mul_le_mul_of_nonneg_left a hp)
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hq))).trans_eq
    (show p*D + (1-p)*D = D by ring)
#print axioms convex_exp
#print axioms interpolate
#print axioms gram_decay
end Sampling.Modes
end ExtensionDecay

/-! ## Causal -/
section ExtensionCausal
open Finset
namespace Sampling.Filters
variable {𝕜 X Y W : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [CompleteSpace W]

theorem causal_response {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (p : ℕ → Y) (a : ℕ → ℕ → Y) (v : W)
    (van : ∀ k j, j ≤ k → a k j = 0)
    (free : HasSum (fun j => L j (p j)) 0)
    (col : ∀ k, HasSum (fun j => L j (a k j)) (if k = 0 then v else 0))
    {R : ℝ} (hr : 0 < R) (bound : ∀ j, ‖p j‖ + ∑ k ∈ range j, ‖a k j‖ ≤ R) :
    HasSum (fun j => L j (p j + ∑ k ∈ range j, a k j)) v := by
  apply row_extension h (fun j => p j + ∑ k ∈ range j, a k j) v hr
  · intro j
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans (bound j))
  intro S
  let n := S.sup id + 1
  have eq (j : ℕ) (hj : j ≤ n) : ∑ k ∈ range n, a k j = ∑ k ∈ range j, a k j := by
    symm
    apply sum_subset (range_mono hj)
    intro k _ hn
    exact van k j (le_of_not_gt (fun lt => hn (mem_range.mpr lt)))
  refine ⟨fun j => p j + ∑ k ∈ range n, a k j,?_,?_,?_⟩
  · intro j
    apply (norm_add_le _ _).trans
    apply le_trans _ (bound j)
    apply add_le_add le_rfl
    rcases le_total j n with le|le
    · rw [eq j le]
      exact norm_sum_le _ _
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono le)
      (fun _ _ _ => norm_nonneg _))
  · intro j hj
    dsimp only
    rw [eq j ((show j ≤ S.sup id from Finset.le_sup (f := id) hj).trans (Nat.le_succ _))]
  have hs := hasSum_sum (s := range n) (f := fun k j => L j (a k j))
    (a := fun k => if k = 0 then v else 0) (fun k _ => col k)
  simpa only [map_add,map_sum,Finset.sum_ite_eq',mem_range,show 0 < n from Nat.succ_pos _,
    if_true,zero_add] using free.add hs

theorem filter_dynamics {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (A : Module.End 𝕜 X) (B : W →L[𝕜] X) (C : X →L[𝕜] Y)
    (free : ∀ x, HasSum (fun j => L j (C ((A^j) x))) 0)
    (col : ∀ k w, HasSum (fun j => L j (if k < j then C ((A^(j-1-k)) (B w)) else 0))
      (if k = 0 then w else 0))
    (x : ℕ → X) (w : ℕ → W) (step : ∀ n, x (n+1) = A (x n) + B (w n))
    (n : ℕ) {R : ℝ} (hr : 0 < R)
    (bound : ∀ j, ‖C ((A^j) (x n))‖ +
      ∑ k ∈ range j, ‖C ((A^(j-1-k)) (B (w (n+k))))‖ ≤ R) :
    HasSum (fun j => L j (C (x (n+j)))) (w n) := by
  let a := fun k j : ℕ => if k < j then C ((A^(j-1-k)) (B (w (n+k)))) else 0
  have rep (j : ℕ) : x (n+j) = (A^j) (x n) + ∑ k ∈ range j, (A^(j-1-k)) (B (w (n+k))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,step,ih,map_add,map_sum, pow_succ' A j,Module.End.mul_apply,
        sum_range_succ,← add_assoc]
      congr 2
      · exact sum_congr rfl fun k hk => by
          rw [show j+1-1-k = j-1-k+1 by have := mem_range.mp hk; omega,pow_succ',Module.End.mul_apply]
      · simp
  have matcha (j k : ℕ) (hk : k ∈ range j) : a k j = C ((A^(j-1-k)) (B (w (n+k)))) :=
    if_pos (mem_range.mp hk)
  have repC (j : ℕ) : C (x (n+j)) = C ((A^j) (x n)) + ∑ k ∈ range j, a k j := by
    rw [rep,map_add,map_sum,sum_congr rfl (matcha j)]
  simp_rw [repC]
  refine causal_response h _ a (w n) (fun k j le => if_neg (not_lt.mpr le)) (free _) ?_ hr ?_
  · intro k
    by_cases hk : k = 0
    · subst k
      simpa [a] using col 0 (w n)
    simpa only [a,if_neg hk] using col k (w (n+k))
  intro j
  rw [sum_congr rfl (fun k hk => congrArg norm (matcha j k hk))]
  exact bound j
#print axioms causal_response
#print axioms filter_dynamics
end Sampling.Filters
end ExtensionCausal

/-! ## ForwardPower -/
section ProofForwardPower
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Sampling.Multipliers
noncomputable section
variable {S X : Type*} [MeasurableSpace S] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {μ : Measure S} (B : X ≃ₗᵢ[ℂ] Lp ℂ 2 μ)

/-- Even an unbounded ambient multiplier can be adjointed if its forward
formula holds for every input of a bounded operator. -/
theorem adjoint_multiplier (V : X →L[ℂ] X) (p : S → ℂ) (hp : Measurable p)
    (rep : ∀ y, (B (V y) : S → ℂ) =ᵐ[μ] fun s => p s * B y s) (x : X) :
    (B (ContinuousLinearMap.adjoint V x) : S → ℂ) =ᵐ[μ] fun s => conj (p s) * B x s := by
  let g := fun s => conj (p s) * B x s
  have hg : MemLp g 2 μ := by
    apply (Lp.memLp (B (V x))).of_le
    · exact (Complex.continuous_conj.measurable.comp hp).aestronglyMeasurable.mul (Lp.memLp (B x)).aestronglyMeasurable
    filter_upwards [rep x] with s hs
    simp [g,hs]
  let z := B.symm (hg.toLp g)
  have ez : (B z : S → ℂ) =ᵐ[μ] g := by
    rw [show B z = hg.toLp g from B.apply_symm_apply _]
    exact MemLp.coeFn_toLp _
  suffices eq : ContinuousLinearMap.adjoint V x = z by rw [eq];exact ez
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,← B.inner_map_map x (V y),
    ← B.inner_map_map z y,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep y,ez] with s hs hz
  rw [hs,hz]
  simp [g,RCLike.inner_apply]
  ring

theorem forward_window {I : Type*} [Countable I] {D : Set S} (hd : MeasurableSet D)
    (l : S → ℂ) (hl : Measurable l) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ s, (l s).re ≤ M) (hi : ∀ s, |(l s).im| ≤ M)
    (V : ℝ → X →L[ℂ] X) (start : ∀ x, V 0 x = x)
    (rep : ∀ t : ℝ, 0 < t → ∀ x, (B (V t x) : S → ℂ) =ᵐ[μ]
      fun s => D.indicator (fun j => Complex.exp (t*l j)) s * B x s)
    (g : I → X) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hL : 0 < L) : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) L := by
  let U : X ≃ₗᵢ[ℝ] Lp ℂ 2 μ := ⟨B.toLinearEquiv.restrictScalars ℝ,B.norm_map⟩
  refine spectral_coordinates U hd (fun s => conj (l s))
    (Complex.continuous_conj.measurable.comp hl) hm
    (fun s => by simpa using hu s) (fun s => by simpa using hi s) V start ?_ g ht frame L hL
  intro t h x
  refine (adjoint_multiplier B (V t) _
    ((((measurable_const (a := (t:ℂ))).mul hl).cexp).indicator hd) (rep t h) x).trans ?_
  apply Eventually.of_forall
  intro s
  change conj (D.indicator (fun j => Complex.exp (t*l j)) s) * B x s =
    D.indicator (fun j => Complex.exp (t*conj (l j))) s * B x s
  by_cases hs : s ∈ D
  · rw [indicator_of_mem hs,indicator_of_mem hs,← Complex.exp_conj,map_mul,Complex.conj_ofReal]
  simp [hs]

theorem principal_window {I : Type*} [Countable I] (a : S → ℂ) (ha : Measurable a)
    {R : ℝ} (bound : ∀ s, ‖a s‖ ≤ R)
    (V : ℝ → X →L[ℂ] X) (rep : ∀ t : ℝ, 0 ≤ t → ∀ x, (B (V t x) : S → ℂ) =ᵐ[μ]
      fun s => (a s) ^ (t:ℂ) * B x s)
    (g : I → X) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hL : 0 < L) : IntegralFrame (fun i t x => ‖⟪x,V t (g i)⟫_ℂ‖^2) L := by
  let D := {s | a s ≠ 0}
  have hd : MeasurableSet D := (ha (measurableSet_singleton 0)).compl
  refine forward_window B hd (fun s => Complex.log (a s)) ha.clog
    (M := max R Real.pi) (Real.pi_pos.le.trans (le_max_right _ _)) ?_ ?_ V ?_ ?_ g ht frame L hL
  · intro s
    rw [Complex.log_re]
    exact ((Real.log_le_self (norm_nonneg _)).trans (bound s)).trans (le_max_left _ _)
  · intro s
    rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi _).trans (le_max_right _ _)
  · intro x
    apply B.injective
    apply Lp.ext
    filter_upwards [rep 0 le_rfl x] with s hs
    simpa using hs
  intro t h x
  refine (rep t h.le x).trans (Eventually.of_forall ?_)
  intro s
  dsimp only
  by_cases hs : a s = 0
  · rw [indicator_of_notMem (show s ∉ D from fun e => e hs),hs,Complex.zero_cpow
      (Complex.ofReal_ne_zero.mpr h.ne')]
  rw [indicator_of_mem (show s ∈ D from hs),Complex.cpow_def_of_ne_zero hs,mul_comm (Complex.log _)]

#print axioms adjoint_multiplier
#print axioms forward_window
#print axioms principal_window
end
end Sampling.Multipliers
end ProofForwardPower

/-! ## LimitRows -/
section ProofLimitRows
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {𝕜 Y W : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- A uniformly bounded, pointwise convergent family can be passed through the row. -/
theorem row_limit {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    (z : ℕ → ℕ → Y) (p : ℕ → Y) {R : ℝ} (hr : 0 < R)
    (b : ∀ m j, ‖z m j‖ ≤ R) (lim : ∀ j, Tendsto (fun m => z m j) atTop (𝓝 (p j))) :
    Tendsto (fun m => ∑' j, L j (z m j)) atTop (𝓝 (∑' j, L j (p j))) := by
  have bp (j : ℕ) : ‖p j‖ ≤ R :=
    le_of_tendsto (lim j).norm (Eventually.of_forall fun m => b m j)
  have sm := (row_convergence h p hr bp).1.hasSum
  have hp : 0 < R+R := by positivity
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨S,hS⟩ := row_tails h (ε/3/(R+R)) (by positivity)
  have fs : Tendsto (fun m => ∑ j ∈ S, (L j (z m j) - L j (p j))) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum S (fun j _ =>
      ((L j).continuous.continuousAt.tendsto.comp (lim j)).sub
        (tendsto_const_nhds (x := L j (p j))))
  filter_upwards [Metric.tendsto_nhds.mp fs (ε/3) (by positivity)] with m hm
  rw [dist_zero_right] at hm
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show ε/3 + ε/3 < ε by linarith)
  apply le_of_tendsto (((row_convergence h (z m) hr (b m)).1.hasSum.sub sm).norm)
  filter_upwards [eventually_ge_atTop S] with F hF
  let d := fun j => z m j - p j
  have bd (j : ℕ) : ‖d j‖ ≤ R+R := (norm_sub_le _ _).trans (add_le_add (b m j) (bp j))
  have tmp := hS (F \ S) sdiff_disjoint (fun j => (↑(R+R) : 𝕜)⁻¹ • d j) (fun j => by
    rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
    exact bd j)
  simp only [map_smul,← Finset.smul_sum,norm_smul,norm_inv,RCLike.norm_ofReal,
    abs_of_pos hp,inv_mul_eq_div,div_lt_div_iff_of_pos_right hp,d,map_sub] at tmp
  rw [← sum_sdiff hF]
  exact (norm_add_le _ _).trans (add_le_add tmp.le hm.le)

/-- Every residue sequence has a limit. Offsets larger than the period are allowed. -/
def HasProfile {E : Type*} [TopologicalSpace E] (N : ℕ) (u : ℕ → E) : Prop :=
  ∀ r : ℕ, ∃ p, Tendsto (fun m : ℕ => u (m*N+r)) atTop (𝓝 p)

def periodicData (𝕜 : Type*) (N : ℕ) (Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : Submodule 𝕜 (ℕ →ᵇ Y) where
  carrier := {y | HasProfile N y}
  zero_mem' := fun _ => ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    intro x y hx hy r
    obtain ⟨p,hp⟩ := hx r
    obtain ⟨q,hq⟩ := hy r
    exact ⟨p+q,hp.add hq⟩
  smul_mem' := by
    intro c y hy r
    obtain ⟨p,hp⟩ := hy r
    exact ⟨c • p,hp.const_smul c⟩

theorem row_profile {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    {N : ℕ} (y : ℕ →ᵇ Y) (p : ℕ → Y)
    (lim : ∀ r : ℕ, Tendsto (fun m : ℕ => y (m*N+r)) atTop (𝓝 (p r))) (r : ℕ) :
    Tendsto (fun m : ℕ => allRows (extendRow h) y (m*N+r)) atTop
      (𝓝 (∑' j, L j (p (r+j)))) := by
  exact row_limit h (fun m j => y (m*N+r+j)) (fun j => p (r+j))
    (show 0 < ‖y‖+1 by positivity) (fun m j => (y.norm_coe_le_norm _).trans (by linarith))
    (fun j => by simpa only [Nat.add_assoc] using lim (r+j))

theorem preserves_profile {L : ℕ → Y →L[𝕜] W} {K : ℝ} (h : RowBound L K)
    {N : ℕ} (y : ℕ →ᵇ Y) (hy : y ∈ periodicData 𝕜 N Y) :
    allRows (extendRow h) y ∈ periodicData 𝕜 N W := by
  change HasProfile N y at hy
  unfold HasProfile at hy
  choose p hp using hy
  exact fun r => ⟨_,row_profile h y p hp r⟩

#print axioms row_limit
#print axioms row_profile
#print axioms preserves_profile
end
end Sampling.Filters
end ProofLimitRows

/-! ## Stable -/
section ProofStable
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Gelfand's formula supplies an absolutely summable majorant in operator norm. -/
theorem stable_powers {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1) :
    Summable (fun n : ℕ => ‖A^n‖) := by
  have hn := ne_top_of_lt ha
  have lt : (spectralRadius ℂ A).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hn ENNReal.one_ne_top).mpr ha
  obtain ⟨q,hq,hq1⟩ := exists_between lt
  have hq0 : 0 < q := ENNReal.toReal_nonneg.trans_lt hq
  have hlim := (ENNReal.tendsto_toReal hn).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one hq0.le hq1)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually (gt_mem_nhds hq),eventually_gt_atTop 0] with n h hpos
  change (ENNReal.ofReal (‖A^n‖ ^ (1 / (n : ℝ)))).toReal < q at h
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at h
  have t := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h.le n
  have nz : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),one_div,inv_mul_cancel₀ nz,
    Real.rpow_one] at t
  rwa [norm_norm]

theorem stable_decay {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1) (x : X) :
    Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (A^n).le_opNorm x) ?_
  simpa using (stable_powers ha).tendsto_atTop_zero.mul_const ‖x‖

theorem column_bound {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) (x : X) (w : ℕ →ᵇ W) (n j : ℕ) :
    ‖C ((A^j) x)‖ + ∑ k ∈ range j, ‖C ((A^(j-1-k)) (B (w (n+k))))‖ ≤
    ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * ‖x‖) +
      ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * (‖B‖ * ‖w‖)) := by
  have sm := stable_powers ha
  apply add_le_add
  · exact C.le_opNorm_of_le (((A^j).le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (sm.le_tsum j (fun _ _ => norm_nonneg _)) (norm_nonneg _)))
  calc
    _ ≤ ∑ k ∈ range j, ‖C‖ * (‖A^(j-1-k)‖ * (‖B‖ * ‖w‖)) :=
      sum_le_sum fun k _ => C.le_opNorm_of_le ((A^(j-1-k)).le_opNorm_of_le
        (B.le_opNorm_of_le (w.norm_coe_le_norm _)))
    _ = ‖C‖ * ((∑ k ∈ range j, ‖A^k‖) * (‖B‖ * ‖w‖)) := by
      rw [← mul_sum,← sum_mul,sum_range_reflect (fun m => ‖A^m‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sm.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (by positivity)) (norm_nonneg _)

variable [CompleteSpace W]

theorem stable_filter {L : ℕ → Y →L[ℂ] W} {K : ℝ} (h : RowBound L K)
    {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (free : ∀ x, HasSum (fun j : ℕ => L j (C ((A^j) x))) 0)
    (col : ∀ (k : ℕ) w, HasSum (fun j => L j (if k < j then C ((A^(j-1-k)) (B w)) else 0))
      (if k = 0 then w else 0))
    (x : ℕ → X) (w : ℕ →ᵇ W) (step : ∀ n, x (n+1) = A (x n) + B (w n))
    (n : ℕ) : HasSum (fun j => L j (C (x (n+j)))) (w n) := by
  have compat (j : ℕ) : ⇑(A.toLinearMap ^ j) = ⇑(A^j) := by
    rw [Module.End.coe_pow,ContinuousLinearMap.coe_pow]
    rfl
  have hsum : 0 ≤ ∑' m : ℕ, ‖A^m‖ := tsum_nonneg (fun _ => norm_nonneg _)
  refine filter_dynamics h A.toLinearMap B C ?_ ?_ x w step n
    (R := ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * ‖x n‖) +
      ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * (‖B‖ * ‖w‖)) + 1) (by positivity) ?_
  · simpa only [compat] using free
  · simpa only [compat] using col
  intro j
  simp only [compat]
  exact (column_bound ha B C (x n) w n j).trans (le_add_of_nonneg_right zero_le_one)

#print axioms stable_powers
#print axioms stable_decay
#print axioms column_bound
#print axioms stable_filter
end
end Sampling.Filters
end ProofStable

/-! ## Response -/
section ProofResponse
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem residue_top {N : ℕ} (hN : 0 < N) (r : ℕ) :
    Tendsto (fun m : ℕ => m*N+r) atTop atTop :=
  tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_right m hN).trans (Nat.le_add_right _ _))
    tendsto_id

omit [InnerProductSpace ℂ W] in
theorem delayed_profile {N : ℕ} (hN : 0 < N) (u : ℕ → W) (hu : HasProfile N u)
    (k : ℕ) : HasProfile N (fun n => if k < n then u (n-1-k) else 0) := by
  intro r
  have hk := Nat.le_mul_of_pos_right (k+1) hN
  obtain ⟨v,hv⟩ := hu ((k+1)*N+r-1-k)
  refine ⟨v,(hv.comp (tendsto_sub_atTop_nat (k+1))).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (k+1)] with m hm
  have hm' := Nat.le_mul_of_pos_right m hN
  simp only [Function.comp_apply,if_pos (show k < m*N+r by omega)]
  congr 1
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right N hm
  omega

omit [CompleteSpace X] in
theorem past_expansion (A : X →L[ℂ] X) (B : W →L[ℂ] X) (x : ℕ → X) (u : ℕ → W)
    (step : ∀ n, x (n+1) = A (x n) + B (u n)) (n : ℕ) :
    x n = (A^n) (x 0) + ∑' k : ℕ, (A^k) (B (if k < n then u (n-1-k) else 0)) := by
  have eq (m : ℕ) :
      x m = (A^m) (x 0) + ∑ k ∈ range m, (A^(m-1-k)) (B (u k)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [step,ih,map_add,map_sum,pow_succ' A m,ContinuousLinearMap.mul_apply,
        sum_range_succ,← add_assoc]
      congr 2
      · exact sum_congr rfl fun k hk => by
          rw [show m+1-1-k = m-1-k+1 by have := mem_range.mp hk; omega,
            pow_succ',ContinuousLinearMap.mul_apply]
      · simp
  rw [eq n,tsum_eq_sum (s := range n) (fun k hk => by simp [mem_range.mpr.mt hk]),
    ← sum_range_reflect (fun k => (A^k) (B (if k < n then u (n-1-k) else 0))) n]
  congr 1
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [if_pos (show n-1-k < n by omega),show n-1-(n-1-k) = k by omega]

theorem state_profile {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) {N : ℕ} (hN : 0 < N) (x : ℕ → X) (u : ℕ →ᵇ W)
    (hu : HasProfile N u) (step : ∀ n, x (n+1) = A (x n) + B (u n)) : HasProfile N x := by
  intro r
  let z := fun k n : ℕ => if k < n then u (n-1-k) else 0
  have tz (k : ℕ) : ∃ q, Tendsto (fun m : ℕ => z k (m*N+r)) atTop (𝓝 q) :=
    delayed_profile hN u hu k r
  choose q hq using tz
  have ht : Tendsto (fun m : ℕ => ∑' k : ℕ, (A^k) (B (z k (m*N+r)))) atTop
      (𝓝 (∑' k : ℕ, (A^k) (B (q k)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((stable_powers ha).mul_right (‖B‖*‖u‖)) ?_ (Eventually.of_forall ?_)
    · intro k
      exact ((A^k).continuous.tendsto _).comp ((B.continuous.tendsto _).comp (hq k))
    intro m k
    apply (A^k).le_opNorm_of_le
    apply B.le_opNorm_of_le
    unfold z
    split
    · exact u.norm_coe_le_norm _
    simp
  refine ⟨_,(((stable_decay ha (x 0)).comp (residue_top hN r)).add ht).congr' ?_⟩
  exact Eventually.of_forall fun m => (past_expansion A B x u step (m*N+r)).symm

theorem observation_record {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {N : ℕ} (hN : 0 < N) (x : ℕ → X) (u : ℕ →ᵇ W)
    (hu : HasProfile N u) (step : ∀ n, x (n+1) = A (x n) + B (u n)) :
    ∃ y : periodicData ℂ N Y, ∀ j, y.val j = C (x j) := by
  have bd (j : ℕ) : ‖C (x j)‖ ≤
      ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * ‖x 0‖) + ‖C‖ * ((∑' m : ℕ, ‖A^m‖) * (‖B‖ * ‖u‖)) := by
    have eq : x j = (A^j) (x 0) + ∑ k ∈ range j, (A^(j-1-k)) (B (u (j-1-(j-1-k)))) := by
      rw [past_expansion A B x u step j,tsum_eq_sum (s := range j)
        (fun k hk => by simp [mem_range.mpr.mt hk]),
        ← sum_range_reflect (fun k => (A^k) (B (if k < j then u (j-1-k) else 0))) j]
      congr 1
      exact sum_congr rfl fun k hk => by rw [if_pos (show j-1-k < j by have := mem_range.mp hk; omega)]
    rw [eq,map_add,map_sum]
    apply (norm_add_le _ _).trans
    apply (add_le_add le_rfl (norm_sum_le _ _)).trans
    have hb := column_bound ha B C (x 0) u 0 j
    simp only [zero_add] at hb
    convert hb using 2
    exact sum_congr rfl fun k hk => by rw [show j-1-(j-1-k) = k by have := mem_range.mp hk; omega]
  let y := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j => C (x j)) _ bd
  refine ⟨⟨y,?_⟩,fun _ => rfl⟩
  intro r
  obtain ⟨p,hp⟩ := state_profile ha B hN x u hu step r
  exact ⟨C p,(C.continuous.tendsto _).comp hp⟩

#print axioms residue_top
#print axioms delayed_profile
#print axioms past_expansion
#print axioms state_profile
#print axioms observation_record
end
end Sampling.Filters
end ProofResponse

/-! ## Criterion -/
section ProofCriterion
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W]

omit [NormedSpace ℂ Y] in
theorem atom_profile {N : ℕ} (hN : 0 < N) (k : ℕ) (v : Y) :
    HasProfile N (atom k v) := by
  intro r
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(residue_top hN r).eventually (eventually_gt_atTop k)] with m hm
  exact (if_neg hm.ne').symm

omit [CompleteSpace X] [CompleteSpace W] in
theorem impulse_step (A : X →L[ℂ] X) (B : W →L[ℂ] X) (k : ℕ) (v : W)
    (n : ℕ) :
    (if k < n+1 then (A^(n+1-1-k)) (B v) else 0) =
      A (if k < n then (A^(n-1-k)) (B v) else 0) + B (atom k v n) := by
  have eq : atom k v n = if n = k then v else 0 := rfl
  rw [eq]
  rcases lt_trichotomy n k with lt|eq|gt
  · simp [lt.ne,not_lt.mpr lt.le,not_lt.mpr (show n+1 ≤ k from lt)]
  · subst n
    simp
  rw [if_pos gt,if_pos (show k < n+1 by omega),if_neg gt.ne',
    show n+1-1-k = n-1-k+1 by omega,pow_succ',ContinuousLinearMap.mul_apply,map_zero,add_zero]

/-- The decoder acts on the entire data subspace. Existence of the measured record
in that subspace is part of the assertion, including for unknown starting states. -/
def Exact (N : ℕ) (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W)) : Prop :=
  ∀ (u : ℕ →ᵇ W), HasProfile N u → ∀ x : ℕ → X,
    (∀ n, x (n+1) = A (x n) + B (u n)) →
    ∃ y : periodicData ℂ N Y, (∀ j, y.val j = C (x j)) ∧ D y = u

def Equations (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (L : ℕ → Y →L[ℂ] W) : Prop :=
  (∀ x, HasSum (fun j : ℕ => L j (C ((A^j) x))) 0) ∧
  ∀ (k : ℕ) w, HasSum (fun j => L j (if k < j then C ((A^(j-1-k)) (B w)) else 0))
    (if k = 0 then w else 0)

omit [CompleteSpace W] in
theorem extract_filter {N : ℕ} (hN : 0 < N) {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {K : ℝ}
    (D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W)) (bd : ‖D‖ ≤ K) (ex : Exact N A B C D) :
    ∃ L : ℕ → Y →L[ℂ] W, RowBound L K ∧ Equations A B C L := by
  let D₀ : periodicData ℂ N Y →L[ℂ] W := (BoundedContinuousFunction.evalCLM ℂ 0).comp D
  have b : ‖D₀‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg D).trans bd)
    intro y
    exact ((D y).norm_coe_le_norm 0).trans
      ((D.le_opNorm y).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _)))
  obtain ⟨L,h,claim⟩ := row_necessary (periodicData ℂ N Y) (atom_profile hN) D₀ b
  refine ⟨L,h,?_,?_⟩
  · intro x
    obtain ⟨y,eq,corr⟩ := ex 0 (fun _ => ⟨0,tendsto_const_nhds⟩) (fun j => (A^j) x)
      (fun n => by simp [pow_succ',ContinuousLinearMap.mul_apply])
    have lim : Tendsto (y.val : ℕ → Y) atTop (𝓝 0) := by
      have ht := (C.continuous.tendsto _).comp (stable_decay ha x)
      rw [map_zero] at ht
      exact ht.congr' (Eventually.of_forall fun j => (eq j).symm)
    have e : D₀ y = 0 := by change D y 0 = 0; rw [corr]; rfl
    simpa only [e,eq] using claim y lim
  intro k w
  obtain ⟨y,eq,corr⟩ := ex (atom k w) (atom_profile hN k w)
    (fun j => if k < j then (A^(j-1-k)) (B w) else 0) (impulse_step A B k w)
  have lim : Tendsto (y.val : ℕ → Y) atTop (𝓝 0) := by
    have ht := (C.continuous.tendsto _).comp
      ((stable_decay ha (B w)).comp ((tendsto_sub_atTop_nat k).comp (tendsto_sub_atTop_nat 1)))
    rw [map_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop k] with j hj
    rw [eq,if_pos hj]
    rfl
  have e : D₀ y = if k = 0 then w else 0 := by
    change D y 0 = _
    rw [corr]
    change (if 0 = k then w else 0) = _
    by_cases hk : k = 0
    · subst k; rfl
    rw [if_neg hk,if_neg (Ne.symm hk)]
  simpa only [e,eq,apply_ite C,map_zero] using claim y lim

theorem build_filter {N : ℕ} (hN : 0 < N) {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {K : ℝ} (hk : 0 ≤ K)
    {L : ℕ → Y →L[ℂ] W} (h : RowBound L K) (eq : Equations A B C L) :
    ∃ D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Exact N A B C D ∧
      ∀ y, D y ∈ periodicData ℂ N W := by
  let D := (allRows (extendRow h)).comp (periodicData ℂ N Y).subtypeL
  refine ⟨D,?_,?_,fun y => preserves_profile h y.val y.property⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hk
    intro y
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro n
    change ‖∑' j, L j (y.val (n+j))‖ ≤ K * ‖y.val‖
    by_cases hy : y.val = 0
    · simp [hy]
    rw [mul_comm]
    exact (row_convergence h _ (norm_pos_iff.mpr hy) (fun j => y.val.norm_coe_le_norm (n+j))).2
  intro u hu x step
  obtain ⟨y,hy⟩ := observation_record ha B C hN x u hu step
  refine ⟨y,hy,?_⟩
  ext n
  change (∑' j, L j (y.val (n+j))) = u n
  simp_rw [hy]
  exact (stable_filter h ha B C eq.1 eq.2 x u step n).tsum_eq

theorem one_sided_iff {N : ℕ} (hN : 0 < N) {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {K : ℝ} (hk : 0 ≤ K) :
    (∃ D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Exact N A B C D) ↔
    ∃ L : ℕ → Y →L[ℂ] W, RowBound L K ∧ Equations A B C L := by
  constructor
  · rintro ⟨D,b,ex⟩
    exact extract_filter hN ha B C D b ex
  rintro ⟨L,h,eq⟩
  obtain ⟨D,b,ex,_⟩ := build_filter hN ha B C hk h eq
  exact ⟨D,b,ex⟩

#print axioms atom_profile
#print axioms impulse_step
#print axioms extract_filter
#print axioms build_filter
#print axioms one_sided_iff
end
end Sampling.Filters
end ProofCriterion

/-! ## AdjointTests -/
section ProofAdjointTests
open Finset Filter Topology MeasureTheory
open scoped ContDiff
namespace Sampling.Tails
noncomputable section
abbrev Jet := ℕ → ℝ → ℂ
def Valid (u : Jet) : Prop := ∀ n t, HasDerivAt (u n) (u (n+1) t) t
def Flat (u : Jet) (t : ℝ) : Prop := ∀ n, u n t = 0
def Tone (u : Jet) (t : ℝ) (w z : ℂ) : Prop := ∀ n, u n t = (-w)^n * z
def turn (a : ℂ) : Function.End Jet := fun u n t => a * u n t - u (n+1) t

theorem turn_commute (a b : ℂ) : Commute (turn a) (turn b) := by
  show turn a * turn b = turn b * turn a
  funext u n t
  change a * (b * u n t - u (n+1) t) - (b * u (n+1) t - u (n+1+1) t) =
    b * (a * u n t - u (n+1) t) - (a * u (n+1) t - u (n+1+1) t)
  ring

theorem turn_valid {u : Jet} (hu : Valid u) (a : ℂ) : Valid (turn a u) :=
  fun n t => ((hu n t).const_mul a).sub (hu (n+1) t)

theorem turn_flat {u : Jet} {t : ℝ} (h : Flat u t) (a : ℂ) : Flat (turn a u) t := by
  intro n
  simp [turn,h n,h (n+1)]

theorem turn_tone {u : Jet} {t : ℝ} {w z : ℂ} (h : Tone u t w z) (a : ℂ) :
    Tone (turn a u) t w ((w+a)*z) := by
  intro n
  simp only [turn,h n,h (n+1),pow_succ]
  ring

variable {J : Type*} [DecidableEq J]
def productTest (α : J → ℂ) (s : Finset J) : Function.End Jet :=
  s.noncommProd (fun j => turn (α j)) (fun _ _ _ _ _ => turn_commute _ _)

theorem product_insert (α : J → ℂ) (s : Finset J) (j : J) (hj : j ∉ s) (u : Jet) :
    productTest α (insert j s) u = turn (α j) (productTest α s u) := by
  unfold productTest
  rw [noncommProd_insert_of_notMem _ _ _ _ hj]
  rfl

theorem product_valid (α : J → ℂ) (s : Finset J) {u : Jet} (h : Valid u) :
    Valid (productTest α s u) := by
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert j s hj ih => rw [product_insert α s j hj]; exact turn_valid ih _

theorem product_flat (α : J → ℂ) (s : Finset J) {u : Jet} {t : ℝ} (h : Flat u t) :
    Flat (productTest α s u) t := by
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert j s hj ih => rw [product_insert α s j hj]; exact turn_flat ih _

theorem product_tone (α : J → ℂ) (s : Finset J) {u : Jet} {t : ℝ} {w z : ℂ}
    (h : Tone u t w z) : Tone (productTest α s u) t w ((∏ j ∈ s, (w+α j))*z) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,one_mul];exact h
  | @insert j s hj ih =>
    rw [product_insert α s j hj,prod_insert hj,mul_assoc]
    exact turn_tone ih _

def orderTest (m : ℕ) (u : Jet) := (turn 0)^[m] u

theorem order_valid (m : ℕ) {u : Jet} (h : Valid u) : Valid (orderTest m u) := by
  induction m with
  | zero => exact h
  | succ n ih => unfold orderTest; rw [Function.iterate_succ_apply']; exact turn_valid ih _

theorem order_flat (m : ℕ) {u : Jet} {t : ℝ} (h : Flat u t) : Flat (orderTest m u) t := by
  induction m with
  | zero => exact h
  | succ n ih => unfold orderTest; rw [Function.iterate_succ_apply']; exact turn_flat ih _

theorem order_tone (m : ℕ) {u : Jet} {t : ℝ} {w z : ℂ} (h : Tone u t w z) :
    Tone (orderTest m u) t w (w^m*z) := by
  induction m with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ n ih =>
    unfold orderTest
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    simpa only [add_zero] using turn_tone ih 0

theorem order_product (m : ℕ) (α : J → ℂ) (s : Finset J) (u : Jet) :
    orderTest m (productTest α s u) = productTest α s (orderTest m u) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    rw [product_insert α s j hj,product_insert α s j hj,← ih]
    have eq : Function.Commute (turn 0) (turn (α j)) := fun x =>
      congrFun (turn_commute 0 (α j)).eq x
    exact eq.iterate_left m _

#print axioms turn_commute
#print axioms turn_valid
#print axioms turn_flat
#print axioms turn_tone
#print axioms product_insert
#print axioms product_valid
#print axioms product_flat
#print axioms product_tone
#print axioms order_valid
#print axioms order_flat
#print axioms order_tone
#print axioms order_product
end
end Sampling.Tails
end ProofAdjointTests

/-! ## BumpTest -/
section ProofBumpTest
open Finset Filter Topology MeasureTheory
open scoped ContDiff
namespace Sampling.Tails
noncomputable section
open Bins
def scale (l r : ℝ) : ℂ := -((↑((-1:ℝ)/(r-l)) : ℂ) * (2 * Real.pi * Complex.I))
def freq (l r : ℝ) (n : ℕ) : ℂ := scale l r * ((n : ℂ)+1)

theorem scale_ne {l r : ℝ} (h : l < r) : scale l r ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne')))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero))

theorem freq_ne {l r : ℝ} (h : l < r) (n : ℕ) : freq l r n ≠ 0 := by
  refine mul_ne_zero (scale_ne h) ?_
  rw [← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

def derivatives (g : ℝ → ℂ) : Jet := fun n => iteratedDeriv n g

theorem smooth_valid {g : ℝ → ℂ} (h : ContDiff ℝ ∞ g) : Valid (derivatives g) := by
  intro n t
  unfold derivatives
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)) t).hasDerivAt

theorem harmonic_tone (l r t : ℝ) (n : ℕ) :
    Tone (derivatives (harmonic l r (n+1))) t (freq l r n) (node l r t ^ (n+1)) := by
  have id (k : ℕ) : iteratedDeriv k (harmonic l r (n+1)) =
      fun s => (-freq l r n)^k * harmonic l r (n+1) s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ,ih]
      funext s
      rw [((harmonic_deriv (l := l) (r := r) (n+1) s).const_mul ((-freq l r n)^k)).deriv,
        show velocity l r (n+1) = -freq l r n by
          simp only [velocity,freq,scale,Nat.cast_succ]; ring,pow_succ]
      ring
  intro k
  exact congrFun (id k) t

def Local (l r δ : ℝ) (n : ℕ) (u : Jet) : Prop :=
  Valid u ∧ Flat u l ∧ Flat u r ∧ ∀ t, l+δ ≤ t → t ≤ r-δ →
    Tone u t (freq l r n) (node l r t ^ (n+1))

/-- The test depends only on the bin, the declared margin and the harmonic. -/
theorem local_test {l r δ : ℝ} (hd : 0 < δ) (hm : 2*δ ≤ r-l) (n : ℕ) :
    ∃ u : Jet, Local l r δ n u := by
  let c := (l+r)/2
  let b : ContDiffBump c := ⟨(r-l)/2-δ/2,(r-l)/2-δ/4,by linarith,by linarith⟩
  let g := fun x : ℝ => (↑(b x) : ℂ) * harmonic l r (n+1) x
  have smooth : ContDiff ℝ ∞ g := by
    have h₁ : ContDiff ℝ ∞ (fun x : ℝ => (↑(b x) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp b.contDiff
    have h₂ : ContDiff ℝ ∞ (fun x : ℝ => (↑((l-x)/(r-l)) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
    exact h₁.mul ((h₂.mul contDiff_const).cexp.pow _)
  have zero (t : ℝ) (ht : b.rOut < dist t c) : Flat (derivatives g) t := by
    have ev : g =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
      filter_upwards [(continuousAt_id.dist (continuousAt_const (y := c))).eventually
        (lt_mem_nhds ht)] with x hx
      simp [g,b.zero_of_le_dist (show b.rOut ≤ dist x c from le_of_lt hx)]
    intro k
    exact (ev.iteratedDeriv_eq k).trans iteratedDeriv_const_zero
  refine ⟨derivatives g,smooth_valid smooth,zero l ?_,zero r ?_,?_⟩
  · rw [Real.dist_eq]
    exact lt_of_lt_of_le (by dsimp [b,c]; linarith) (neg_le_abs (l-c))
  · rw [Real.dist_eq]
    exact lt_of_lt_of_le (by dsimp [b,c]; linarith) (le_abs_self (r-c))
  intro t hl hr
  have mem : t ∈ Metric.ball c b.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [b,c]
    constructor <;> linarith
  have ev : g =ᶠ[𝓝 t] harmonic l r (n+1) := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball mem] with x hx
    simp [g,hx]
  intro k
  exact (ev.iteratedDeriv_eq k).trans (harmonic_tone l r t n k)

#print axioms scale_ne
#print axioms freq_ne
#print axioms smooth_valid
#print axioms harmonic_tone
#print axioms local_test
end
end Sampling.Tails
end ProofBumpTest

/-! ## Integrals -/
section ProofIntegrals
open Finset Filter Topology MeasureTheory Set
namespace Sampling.Tails
noncomputable section
variable {l r t : ℝ} {u v : Jet}

theorem valid_continuous (h : Valid u) (n : ℕ) : Continuous (u n) :=
  continuous_iff_continuousAt.mpr fun t => (h n t).continuousAt

/-- The integral vanishes for every smooth background with vanishing m-th derivative. -/
theorem kill_background (m : ℕ) (hu : Valid u) (hl : Flat u l) (hr : Flat u r)
    (hv : Valid v) (hm : ∀ x, v m x = 0) :
    (∫ x in l..r, orderTest m u 0 x * v 0 x) = 0 := by
  induction m generalizing v with
  | zero => simp [hm]
  | succ m ih =>
    let a := orderTest m u
    have ha : Valid a := order_valid m hu
    have al : a 0 l = 0 := order_flat m hl 0
    have ar : a 0 r = 0 := order_flat m hr 0
    have h₁ := ((valid_continuous ha 1).mul (valid_continuous hv 0)).intervalIntegrable l r (μ := volume)
    have h₂ := ((valid_continuous ha 0).mul (valid_continuous hv 1)).intervalIntegrable l r (μ := volume)
    change IntervalIntegrable (fun x => a 1 x * v 0 x) volume l r at h₁
    change IntervalIntegrable (fun x => a 0 x * v 1 x) volume l r at h₂
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x (_ : x ∈ uIcc l r) => (ha 0 x).mul (hv 0 x)) (h₁.add h₂)
    have ht : (∫ x in l..r, a 0 x * v 1 x) = 0 :=
      ih (v := fun j => v (j+1)) (fun j => hv (j+1)) hm
    change (∫ x in l..r, a 1 x * v 0 x + a 0 x * v 1 x) =
      a 0 r * v 0 r - a 0 l * v 0 l at ft
    rw [intervalIntegral.integral_add h₁ h₂,ht,ar,al,zero_mul,zero_mul,sub_zero,add_zero] at ft
    have eq : orderTest (m+1) u = turn 0 a := Function.iterate_succ_apply' _ _ _
    simp only [eq,turn,zero_mul,zero_sub,neg_mul,intervalIntegral.integral_neg,ft,neg_zero]

def kernel (a : ℂ) (t x : ℝ) := Complex.exp ((-a) * (↑(x-t) : ℂ))
def pulse (a : ℂ) (t : ℝ) : ℝ → ℂ := (Ioi t).indicator (kernel a t)

theorem kernel_deriv (a : ℂ) (t x : ℝ) :
    HasDerivAt (kernel a t) (-a * kernel a t x) x := by
  have d := (((hasDerivAt_id' x).sub_const t).ofReal_comp.const_mul (-a)).cexp
  rw [mul_comm (-a)]
  simpa only [kernel,Complex.ofReal_one,mul_one] using d

theorem tail_integral (a : ℂ) (hu : Valid u) (hr : Flat u r) (t : ℝ) :
    (∫ x in t..r, turn a u 0 x * kernel a t x) = u 0 t := by
  have hk : Continuous (kernel a t) :=
    continuous_iff_continuousAt.mpr fun x => (kernel_deriv a t x).continuousAt
  have hd (x : ℝ) : HasDerivAt (fun x => -(u 0 x * kernel a t x))
      (turn a u 0 x * kernel a t x) x := by
    convert ((hu 0 x).mul (kernel_deriv a t x)).neg using 1
    simp only [turn]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((valid_continuous (turn_valid hu a) 0).mul hk).intervalIntegrable t r)]
  simp [hr 0,kernel]

def Pairing (l r : ℝ) (q f : ℝ → ℂ) (c : ℂ) : Prop :=
  IntervalIntegrable f volume l r ∧ (∫ x in l..r, q x * f x) = c

theorem pair_pulse (a : ℂ) (hu : Valid u) (hr : Flat u r) (ht : t ∈ Icc l r) :
    Pairing l r (turn a u 0) (pulse a t) (u 0 t) := by
  have hk : Continuous (kernel a t) :=
    continuous_iff_continuousAt.mpr fun x => (kernel_deriv a t x).continuousAt
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)).mp
      (hk.intervalIntegrable l r)).indicator measurableSet_Ioi
  have eq (x : ℝ) : turn a u 0 x * pulse a t x =
      (Ioi t).indicator (fun y => turn a u 0 y * kernel a t y) x := by
    simp [pulse,Set.indicator,mul_ite]
  simp_rw [eq]
  have sets : Ioi t ∩ Ioc l r = Ioc t r := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩
  rw [intervalIntegral.integral_of_le (ht.1.trans ht.2),
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,sets,← intervalIntegral.integral_of_le ht.2,
    tail_integral a hu hr]

variable {q f g : ℝ → ℂ} {c d : ℂ}
theorem pair_add (hq : Continuous q) (hf : Pairing l r q f c) (hg : Pairing l r q g d) :
    Pairing l r q (fun x => f x + g x) (c+d) := by
  refine ⟨hf.1.add hg.1,?_⟩
  simp only [mul_add]
  rw [intervalIntegral.integral_add (hf.1.continuousOn_mul hq.continuousOn)
    (hg.1.continuousOn_mul hq.continuousOn),hf.2,hg.2]

theorem pair_scale (a : ℂ) (hf : Pairing l r q f c) :
    Pairing l r q (fun x => a * f x) (a*c) := by
  refine ⟨hf.1.const_mul a,?_⟩
  simp_rw [mul_left_comm (q _) a,intervalIntegral.integral_const_mul,hf.2]

theorem pair_sum {I : Type*} (s : Finset I) (hq : Continuous q)
    (F : I → ℝ → ℂ) (b : I → ℂ) (h : ∀ i ∈ s, Pairing l r q (F i) (b i)) :
    Pairing l r q (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, b i) := by
  have hi := fun i hi => (h i hi).1
  constructor
  · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hi
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun i hi' => (hi i hi').continuousOn_mul hq.continuousOn)]
  exact sum_congr rfl fun i hi' => (h i hi').2

theorem pair_reading (lr : l ≤ r) (hu : Valid u) (z : ℝ → ℂ)
    (db : Bins.Drift l r z (fun x => f x + g x)) (hf : IntervalIntegrable f volume l r)
    (hg : Pairing l r (u 0) g c) :
    Bins.reading l r (u 0) (u 1) z f = c := by
  have hz := Bins.drift_continuous db (hf.add hg.1)
  have hi := ((valid_continuous hu 1).intervalIntegrable l r (μ := volume)).mul_continuousOn hz
  have hp := Bins.primitive_product lr (u 0) (u 1) z _ (hu 0) (valid_continuous hu 1)
    db (hf.add hg.1)
  unfold Bins.reading
  rw [← hp]
  simp only [mul_add,← add_assoc]
  rw [intervalIntegral.integral_add (hi.add (hf.continuousOn_mul (valid_continuous hu 0).continuousOn))
    (hg.1.continuousOn_mul (valid_continuous hu 0).continuousOn),add_sub_cancel_left,hg.2]

#print axioms valid_continuous
#print axioms kill_background
#print axioms kernel_deriv
#print axioms tail_integral
#print axioms pair_pulse
#print axioms pair_add
#print axioms pair_scale
#print axioms pair_sum
#print axioms pair_reading
end
end Sampling.Tails
end ProofIntegrals

/-! ## TailRecovery -/
section ProofTailRecovery
open Finset Filter Topology MeasureTheory Set
namespace Sampling.Tails
noncomputable section
open Bins Jets
variable {I J : Type*} [DecidableEq J] [Fintype J] {l r δ t : ℝ} {n : ℕ} {u : Jet}

def weight (m : ℕ) (α : J → ℂ) (u : Jet) := productTest α univ (orderTest m u)
def group (α : J → ℂ) (t : ℝ) (a : J → ℂ) (x : ℝ) :=
  ∑ j : J, a j * pulse (α j) t x

theorem weight_valid (m : ℕ) (α : J → ℂ) (h : Valid u) : Valid (weight m α u) :=
  product_valid _ _ (order_valid _ h)

theorem pulse_response (m : ℕ) (α : J → ℂ) (j : J) (h : Valid u) (hr : Flat u r)
    (ht : t ∈ Icc l r) {w z : ℂ} (hz : Tone u t w z) :
    Pairing l r (weight m α u 0) (pulse (α j) t)
      ((∏ i ∈ univ.erase j, (w+α i))*(w^m*z)) := by
  let p := productTest α (univ.erase j) (orderTest m u)
  have hp := product_valid α (univ.erase j) (order_valid m h)
  have ep := product_flat α (univ.erase j) (order_flat m hr)
  have eq : weight m α u = turn (α j) p := by
    have e := product_insert α (univ.erase j) j (notMem_erase _ _) (orderTest m u)
    rw [insert_erase (mem_univ j)] at e
    exact e
  have val : p 0 t = (∏ i ∈ univ.erase j, (w+α i))*(w^m*z) := by
    simpa only [pow_zero,one_mul] using product_tone α (univ.erase j) (order_tone m hz) 0
  rw [eq,← val]
  exact pair_pulse _ hp ep ht

theorem group_response (m : ℕ) (α a : J → ℂ) (h : Valid u) (hr : Flat u r)
    (ht : t ∈ Icc l r) {z : ℂ} (hz : Tone u t (freq l r n) z) :
    Pairing l r (weight m α u 0) (group α t a)
      (freq l r n ^ m * (z * (ratePoly (scale l r) α a).eval (n : ℂ))) := by
  have eq : ∑ j : J, a j * ((∏ i ∈ univ.erase j, (freq l r n + α i)) *
      (freq l r n ^ m * z)) = freq l r n ^ m * (z * (ratePoly (scale l r) α a).eval (n : ℂ)) := by
    simp only [ratePoly,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_prod,
      Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,mul_sum]
    apply sum_congr rfl
    intro j _
    have he (i : J) : freq l r n + α i = scale l r * (n:ℂ) + (scale l r+α i) := by
      unfold freq
      ring
    simp_rw [he]
    ring
  rw [← eq]
  exact pair_sum univ (valid_continuous (weight_valid m α h) 0)
    (fun j x => a j * pulse (α j) t x) _
    (fun j _ => pair_scale _ (pulse_response m α j h hr ht hz))

def forcing (s : Finset I) (τ : I → ℝ) (α : J → ℂ) (l : ℝ)
    (p : Jet) (old : J → ℂ) (a : I → J → ℂ) (x : ℝ) :=
  (p 0 x + group α l old x) + ∑ i ∈ s, group α (τ i) (a i) x

def measure (l r : ℝ) (m : ℕ) (α : J → ℂ) (u : Jet) (y f : ℝ → ℂ) :=
  reading l r (weight m α u 0) (weight m α u 1) y f

def Record (l r : ℝ) (m : ℕ) (s : Finset I) (τ : I → ℝ) (α : J → ℂ)
    (a : I → J → ℂ) (y f : ℝ → ℂ) : Prop :=
  IntervalIntegrable f volume l r ∧ ∃ (p : Jet) (old : J → ℂ),
    Valid p ∧ (∀ x, p m x = 0) ∧
    Drift l r y (fun x => f x + forcing s τ α l p old a x)

theorem weak_rates (h : l < r) (hd : 0 < δ) (m : ℕ) (s : Finset I) (τ : I → ℝ)
    (α : J → ℂ) (a : I → J → ℂ) (y f : ℝ → ℂ)
    (times : ∀ i ∈ s, l+δ ≤ τ i ∧ τ i ≤ r-δ)
    (recY : Record l r m s τ α a y f) (loc : Local l r δ n u) :
    measure l r m α u y f = freq l r n ^ m *
      ∑ i ∈ s, node l r (τ i)^(n+1) * (ratePoly (scale l r) α (a i)).eval (n:ℂ) := by
  obtain ⟨hf,p,old,hp,hm,dr⟩ := recY
  obtain ⟨hu,hl,hr,tone⟩ := loc
  have hv := weight_valid m α hu
  have hc := valid_continuous hv 0
  have bg : Pairing l r (weight m α u 0) (p 0) 0 := by
    refine ⟨(valid_continuous hp 0).intervalIntegrable l r,?_⟩
    unfold weight
    rw [← order_product]
    exact kill_background m (product_valid α univ hu) (product_flat α univ hl)
      (product_flat α univ hr) hp hm
  have zero : Tone u l (freq l r n) 0 := fun k => by rw [hl k,mul_zero]
  have prev : Pairing l r (weight m α u 0) (group α l old) 0 := by
    simpa only [zero_mul,mul_zero] using group_response m α old hu hr (t := l)
      (show l ∈ Icc l r from ⟨le_rfl,h.le⟩) zero
  have first := pair_add hc bg prev
  rw [add_zero] at first
  apply pair_reading h.le hv y dr hf
  rw [mul_sum,← zero_add (∑ i ∈ s, freq l r n ^ m * (node l r (τ i)^(n+1) *
    (ratePoly (scale l r) α (a i)).eval (n:ℂ)))]
  apply pair_add hc first
  apply pair_sum s hc
  intro i hi
  obtain ⟨a₁,a₂⟩ := times i hi
  exact group_response m α (a i) hu hr ⟨by linarith,by linarith⟩ (tone _ a₁ a₂)

theorem from_weak_rates [DecidableEq I] [Nonempty J] (hd : 0 < δ) (hm : 2*δ ≤ r-l)
    (m : ℕ) (s : Finset I) (τ : I → ℝ) (times : ∀ i ∈ s, l+δ ≤ τ i ∧ τ i ≤ r-δ)
    (distinct : Set.InjOn τ (s : Set I)) (α : J → ℂ) (ha : Function.Injective α)
    (a b : I → J → ℂ) (y f y' f' : ℝ → ℂ)
    (recY : Record l r m s τ α a y f) (recY' : Record l r m s τ α b y' f')
    (U : ℕ → Jet) (localU : ∀ n, Local l r δ n (U n))
    (same : ∀ n < s.card * Fintype.card J,
      measure l r m α (U n) y f = measure l r m α (U n) y' f') :
    ∀ i ∈ s, a i = b i := by
  have h : l < r := by linarith
  have mem (i : I) (hi : i ∈ s) : τ i ∈ Ioc l r := by
    obtain ⟨a₁,a₂⟩ := times i hi
    exact ⟨by linarith,by linarith⟩
  refine recover_rates s (fun i => node l r (τ i)) ?_ ?_ (scale_ne h) α ha a b ?_
  · exact fun _ hi _ hj e => distinct hi hj (node_injective h (mem _ hi) (mem _ hj) e)
  · exact fun _ _ => Complex.exp_ne_zero _
  · intro n hn
    have eq := same n hn
    rw [weak_rates h hd m s τ α a y f times recY (localU n),
      weak_rates h hd m s τ α b y' f' times recY' (localU n)] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ (freq_ne h n)) eq

#print axioms weight_valid
#print axioms pulse_response
#print axioms group_response
#print axioms weak_rates
#print axioms from_weak_rates
end
end Sampling.Tails
end ProofTailRecovery

/-! ## UnknownTimes -/
section ProofUnknownTimes
open Finset Filter Topology MeasureTheory
namespace Sampling.Tails
noncomputable section
open Polynomial
variable {J : Type*} [DecidableEq J] [Fintype J] {l r δ : ℝ} {m s : ℕ}
def polynomialJet (p : ℂ[X]) : Jet := fun k t => (derivative^[k] p).eval (t:ℂ)

theorem polynomial_valid (p : ℂ[X]) : Valid (polynomialJet p) := by
  intro k t
  unfold polynomialJet
  rw [Function.iterate_succ_apply']
  exact ((derivative^[k] p).hasDerivAt (t:ℂ)).comp_ofReal

omit [DecidableEq J] in
theorem polynomial_background {p : ℂ[X]} (hd : p = 0 ∨ p.natDegree < m)
    (S : Finset ℝ) (α : J → ℂ) (a : ℝ → J → ℂ) (old : J → ℂ) (y f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume l r)
    (h : Bins.Drift l r y (fun x => f x + forcing S id α l (polynomialJet p) old a x)) :
    Record l r m S id α a y f := by
  refine ⟨hf,polynomialJet p,old,polynomial_valid p,?_,h⟩
  intro x
  rcases hd with h0|hlt
  · simp [polynomialJet,h0]
  simp [polynomialJet,iterate_derivative_eq_zero hlt]

def Train (l r δ : ℝ) (m s : ℕ) (α : J → ℂ) (S : Finset ℝ)
    (a : ℝ → J → ℂ) (y f : ℝ → ℂ) : Prop :=
  S.card ≤ s ∧ (∀ t ∈ S, l+δ ≤ t ∧ t ≤ r-δ) ∧ (∀ t, t ∈ S ↔ a t ≠ 0) ∧
    Record l r m S id α a y f

omit [DecidableEq J] in
theorem enlarge_record {S T : Finset ℝ} (sub : S ⊆ T) {α : J → ℂ} {a : ℝ → J → ℂ}
    {y f : ℝ → ℂ} (supp : ∀ t, t ∈ S ↔ a t ≠ 0) (h : Record l r m S id α a y f) :
    Record l r m T id α a y f := by
  obtain ⟨hf,p,old,hp,hm,dr⟩ := h
  refine ⟨hf,p,old,hp,hm,?_⟩
  have e : forcing S id α l p old a = forcing T id α l p old a := by
    funext x
    unfold forcing
    congr 1
    apply sum_subset sub
    intro t _ ht
    have eq : a t = 0 := not_ne_iff.mp (fun hn => ht ((supp t).mpr hn))
    simp [group,eq]
  rwa [← e]

/-- One choice of 2sd scalar tests works simultaneously for all unknown
supports of size at most s, all old tails and all admissible backgrounds. -/
theorem unknown_times [Nonempty J] (hd : 0 < δ) (hm : 2*δ ≤ r-l)
    (m s : ℕ) (α : J → ℂ) (ha : Function.Injective α) :
    ∃ U : ℕ → Jet, (∀ n, Local l r δ n (U n)) ∧
      ∀ (S T : Finset ℝ) (a b : ℝ → J → ℂ) (y f y' f' : ℝ → ℂ),
        Train l r δ m s α S a y f → Train l r δ m s α T b y' f' →
        (∀ n < 2*s*Fintype.card J, measure l r m α (U n) y f = measure l r m α (U n) y' f') →
        S = T ∧ a = b := by
  choose U hU using local_test hd hm
  refine ⟨U,hU,?_⟩
  rintro S T a b y f y' f' ⟨hs,ts,sa,ra⟩ ⟨ht,tt,sb,rb⟩ same
  have bound : (S ∪ T).card ≤ 2*s := (card_union_le S T).trans (by omega)
  have times (t : ℝ) (ht : t ∈ S ∪ T) : l+δ ≤ id t ∧ id t ≤ r-δ :=
    (mem_union.mp ht).elim (ts t) (tt t)
  have eq := from_weak_rates hd hm m (S ∪ T) id times (Set.injOn_id _) α ha a b y f y' f'
    (enlarge_record subset_union_left sa ra) (enlarge_record subset_union_right sb rb) U hU
    (fun n hn => same n (hn.trans_le (Nat.mul_le_mul_right _ bound)))
  have ab : a = b := by
    funext t
    by_cases h : t ∈ S ∪ T
    · exact eq t h
    have h₁ : a t = 0 := not_ne_iff.mp (fun he => h (mem_union_left _ ((sa t).mpr he)))
    have h₂ : b t = 0 := not_ne_iff.mp (fun he => h (mem_union_right _ ((sb t).mpr he)))
    exact h₁.trans h₂.symm
  refine ⟨?_,ab⟩
  ext t
  rw [sa,sb,ab]

#print axioms polynomial_valid
#print axioms polynomial_background
#print axioms enlarge_record
#print axioms unknown_times
end
end Sampling.Tails
end ProofUnknownTimes

/-! ## ClockAlgebra -/
section ProofClockAlgebra
open Filter Topology Module NormedSpace
namespace Sampling.Clocks
noncomputable section
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    [FiniteDimensional ℂ D]
def flow (a : D) (t : ℝ) := exp ((t:ℂ) • a)

omit [FiniteDimensional ℂ D] [CompleteSpace D] in
theorem start (a : D) : flow a 0 = 1 := by simp [flow]

omit [FiniteDimensional ℂ D] in
theorem law (a : D) (t u : ℝ) : flow a (t+u) = flow a t * flow a u := by
  letI : NormedAlgebra ℚ D := .restrictScalars ℚ ℂ D
  unfold flow
  rw [Complex.ofReal_add,add_smul,exp_add_of_commute (((Commute.refl a).smul_left _).smul_right _)]

omit [FiniteDimensional ℂ D] in
theorem derivative (a : D) (t : ℝ) : HasDerivAt (flow a) (flow a t * a) t := by
  have h := (hasDerivAt_exp_smul_const a (t:ℂ)).scomp t Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,one_smul,flow] using h

theorem inverse_mem (a : D) (P : Subalgebra ℂ D) {t : ℝ} (ht : flow a t ∈ P) :
    flow a (-t) ∈ P := by
  let x : P := ⟨flow a t,ht⟩
  let F : Module.End ℂ P := LinearMap.mul ℂ P x
  have inv : flow a (-t) * flow a t = 1 := by rw [← law,neg_add_cancel,start]
  have inj : Function.Injective F := by
    intro b c e
    have eq : flow a t * (b : D) = flow a t * (c : D) := congrArg Subtype.val e
    apply Subtype.ext
    simpa only [← mul_assoc,inv,one_mul] using congrArg (fun w => flow a (-t) * w) eq
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp inj) 1
  have eq : flow a t * (y : D) = 1 := congrArg Subtype.val hy
  have hy' : (y : D) = flow a (-t) := by
    simpa only [← mul_assoc,inv,one_mul,mul_one] using congrArg (fun w => flow a (-t) * w) eq
  rw [← hy']
  exact y.property

theorem full_group (a : D) (P : Subalgebra ℂ D) {h k : ℝ} (irr : Irrational (h/k))
    (u : flow a h ∈ P) (v : flow a k ∈ P) (t : ℝ) : flow a t ∈ P := by
  let S : AddSubgroup ℝ := {
    carrier := {s | flow a s ∈ P}
    zero_mem' := by change flow a 0 ∈ P;rw [start];exact P.one_mem
    add_mem' := by
      intro s z hs hz
      change flow a (s+z) ∈ P
      rw [law]
      exact P.mul_mem hs hz
    neg_mem' := by intro s hs; exact inverse_mem a P hs
  }
  have sub : ({h,k} : Set ℝ) ⊆ S := by
    intro b hb
    rcases Set.mem_insert_iff.mp hb with e|e
    · exact e.symm ▸ (show h ∈ S from u)
    have e' : b = k := e
    exact e'.symm ▸ (show k ∈ S from v)
  have den : Dense (S : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr irr).mono ((AddSubgroup.closure_le S).mpr sub)
  have ct : Continuous (flow a) := continuous_iff_continuousAt.mpr fun s =>
    (derivative a s).continuousAt
  have cl : IsClosed (P : Set D) := P.toSubmodule.closed_of_finiteDimensional
  have inc : (S : Set ℝ) ⊆ flow a ⁻¹' (P : Set D) := fun _ hs => hs
  exact closure_minimal inc (cl.preimage ct) (den t)

theorem generator_mem (a : D) (P : Subalgebra ℂ D) (h : ∀ t : ℝ, flow a t ∈ P) : a ∈ P := by
  let M := P.toSubmodule
  letI : IsClosed (M : Set D) := M.closed_of_finiteDimensional
  let q : D →L[ℂ] (D ⧸ M) := M.mkQ.mkContinuous 1
    (fun x => by rw [one_mul];exact Submodule.Quotient.norm_mk_le M x)
  have mem (w : D) : q w = 0 ↔ w ∈ M := Submodule.Quotient.mk_eq_zero M
  have zero : (fun t : ℝ => q (flow a t)) = fun _ => 0 := funext fun t => (mem _).mpr (h t)
  have d (s : ℝ) := (q.hasFDerivAt.comp_hasDerivAt (s:ℂ) (hasDerivAt_exp_smul_const a (s:ℂ))).scomp
    s Complex.ofRealCLM.hasDerivAt
  have d₀ : HasDerivAt (fun t : ℝ => q (flow a t)) (q a) 0 := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul,
      Complex.ofReal_zero,zero_smul,exp_zero,one_mul,flow] using d 0
  rw [zero] at d₀
  exact (mem a).mp (d₀.unique (hasDerivAt_const _ _))

theorem exponential_mem (P : Subalgebra ℂ D) {a : D} (ha : a ∈ P) (t : ℝ) : flow a t ∈ P := by
  have cl : IsClosed (P : Set D) := P.toSubmodule.closed_of_finiteDimensional
  apply cl.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) ((t:ℂ) • a))
  exact Eventually.of_forall fun s => P.sum_mem (fun n _ =>
    P.smul_mem (P.pow_mem (P.smul_mem ha _) _) _)

theorem generated_algebra (a : D) {h k : ℝ} (irr : Irrational (h/k)) :
    Algebra.adjoin ℂ ({flow a h,flow a k} : Set D) = Algebra.adjoin ℂ ({a} : Set D) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro b hb
    have ha : a ∈ Algebra.adjoin ℂ ({a} : Set D) := Algebra.subset_adjoin (Set.mem_singleton a)
    rcases Set.mem_insert_iff.mp hb with e|e
    · rw [e]
      exact exponential_mem _ ha h
    rw [show b = flow a k from e]
    exact exponential_mem _ ha k
  apply Algebra.adjoin_le
  intro b hb
  rw [show b = a from hb]
  exact generator_mem a _ (full_group a _ irr (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp)))

#print axioms start
#print axioms law
#print axioms derivative
#print axioms inverse_mem
#print axioms full_group
#print axioms generator_mem
#print axioms exponential_mem
#print axioms generated_algebra
end
end Sampling.Clocks


namespace Sampling.Clocks
open Filter Topology Module NormedSpace
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

/-- Includes complex scalar unwrapping and generator uniqueness in a common algebra. -/
theorem two_exponentials {h k : ℝ} (irr : Irrational (h/k)) {a b : D}
    (hu : flow a h = flow b h) (hv : flow a k = flow b k) : a = b := by
  let S : AddSubgroup ℝ := {
    carrier := {s | flow a s = flow b s}
    zero_mem' := by change flow a 0 = flow b 0;rw [start,start]
    add_mem' := by
      intro s t hs ht
      change flow a s = flow b s at hs
      change flow a t = flow b t at ht
      change flow a (s+t) = flow b (s+t)
      rw [law,law,hs,ht]
    neg_mem' := by
      intro t ht
      change flow a t = flow b t at ht
      change flow a (-t) = flow b (-t)
      calc
        _ = flow a (-t) * (flow b t * flow b (-t)) := by rw [← law,add_neg_cancel,start,mul_one]
        _ = _ := by rw [← ht,← mul_assoc,← law,neg_add_cancel,start,one_mul]
  }
  have sub : ({h,k} : Set ℝ) ⊆ S := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with e|e
    · subst t
      exact hu
    rw [show t = k from e]
    exact hv
  have den : Dense (S : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr irr).mono ((AddSubgroup.closure_le S).mpr sub)
  have ct (x : D) : Continuous (flow x) := continuous_iff_continuousAt.mpr fun t =>
    (derivative x t).continuousAt
  have eq : flow a = flow b := Continuous.ext_on den (ct a) (ct b) (fun _ ht => ht)
  have d := derivative a 0
  rw [start,one_mul,eq] at d
  simpa only [start,one_mul] using d.unique (derivative b 0)
#print axioms two_exponentials
end Sampling.Clocks
end ProofClockAlgebra

/-! ## Zeros -/
section ProofZeros
open Filter Topology Set Metric
namespace Sampling.Zeros
noncomputable section
def half : Set ℂ := {z | 0 < z.re}
def disk : Set ℂ := ball 0 1
def toDisk (a : ℝ) (z : ℂ) := (z-a)/(z+a)
def fromDisk (a : ℝ) (w : ℂ) := (a:ℂ)*(1+w)/(1-w)
variable {a x K : ℝ} {z w : ℂ}

theorem plus_ne (ha : 0 < a) (hz : z ∈ half) : z + (a:ℂ) ≠ 0 := by
  have h : 0 < (z+a).re := by simpa using add_pos (show 0 < z.re from hz) ha
  exact fun e => by rw [e] at h; exact lt_irrefl _ h

theorem disk_map (ha : 0 < a) : MapsTo (toDisk a) half disk := by
  intro z hz
  rw [disk,mem_ball_zero_iff,toDisk,norm_div,div_lt_one (norm_pos_iff.mpr (plus_ne ha hz))]
  have sq : ‖z - (a:ℂ)‖^2 < ‖z + (a:ℂ)‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [mul_pos (show 0 < z.re from hz) ha]
  exact lt_of_not_ge (fun h => sq.not_ge (pow_le_pow_left₀ (norm_nonneg _) h 2))

theorem diff_ne (hw : w ∈ disk) : 1 - w ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  subst w
  simp [disk] at hw

theorem half_map (ha : 0 < a) : MapsTo (fromDisk a) disk half := by
  intro w hw
  have h : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have sq : w.re*w.re + w.im*w.im < 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  change 0 < ((a:ℂ)*(1+w)/(1-w)).re
  rw [Complex.div_re]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.sub_im,Complex.add_im,
    Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    zero_mul,zero_add,zero_sub,sub_zero]
  have pos := Complex.normSq_pos.mpr (diff_ne hw)
  rw [← add_div]
  exact div_pos (by nlinarith [mul_pos ha (sub_pos.mpr sq)]) pos

theorem back (ha : 0 < a) (hz : z ∈ half) : fromDisk a (toDisk a z) = z := by
  apply (div_eq_iff (diff_ne (disk_map ha hz))).mpr
  unfold toDisk
  have := plus_ne ha hz
  field_simp
  ring

def Bounded (K : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F half ∧ ∀ z ∈ half, ‖F z‖ ≤ K

/-- Divide off one real zero without increasing the bound on the half-plane. -/
theorem divide_zero (ha : 0 < a) {F : ℂ → ℂ} (h : Bounded K F) (zero : F a = 0) :
    ∃ G, Bounded K G ∧ ∀ z ∈ half, F z = toDisk a z * G z := by
  let f := F ∘ fromDisk a
  have hf : DifferentiableOn ℂ f disk := h.1.comp
    ((differentiableOn_const _).mul (differentiableOn_const _ |>.add differentiableOn_id)
       |>.div ((differentiableOn_const _).sub differentiableOn_id) (fun _ hw => diff_ne hw))
    (half_map ha)
  have f0 : f 0 = 0 := by simp [f,fromDisk,zero]
  have nh : disk ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ zero_lt_one
  have ds := (Complex.differentiableOn_dslope nh).mpr hf
  have td : DifferentiableOn ℂ (toDisk a) half :=
    (differentiableOn_id.sub (differentiableOn_const _)).div
      (differentiableOn_id.add (differentiableOn_const _)) (fun _ hz => plus_ne ha hz)
  refine ⟨dslope f 0 ∘ toDisk a,⟨ds.comp td (disk_map ha),?_⟩,?_⟩
  · intro z hz
    have bm : MapsTo f (ball 0 1) (closedBall (f 0) K) := by
      intro w hw
      rw [f0,mem_closedBall_zero_iff]
      exact h.2 _ (half_map ha hw)
    simpa only [div_one,Function.comp_apply] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hf bm (disk_map ha hz)
  intro z hz
  have eq := sub_smul_dslope f 0 (toDisk a z)
  rw [sub_zero,smul_eq_mul,f0,sub_zero,show f (toDisk a z) = F z from congrArg F (back ha hz)] at eq
  exact eq.symm

#print axioms plus_ne
#print axioms disk_map
#print axioms diff_ne
#print axioms half_map
#print axioms back
#print axioms divide_zero
end
end Sampling.Zeros
end ProofZeros

/-! ## ScaleZeros -/
section ProofScaleZeros
open Filter Topology Metric Finset
namespace Sampling.Zeros
noncomputable section
variable {x K a : ℝ} {F : ℂ → ℂ}

theorem loss (hx : 0 < x) (ha : x < a) {s : ℝ} (hs : 0 ≤ s) :
    ‖toDisk a x‖ * (1 + (x/a+s)) ≤ 1 + s := by
  have ap := hx.trans ha
  rw [toDisk,← Complex.ofReal_sub,← Complex.ofReal_add,← Complex.ofReal_div,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_neg (sub_neg.mpr ha),abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_pos hx ap,mul_nonneg (mul_nonneg hx.le ap.le) hs]

theorem finite_decay (hx : 0 < x) (S : Finset ℝ)
    (h : Bounded K F) (zero : ∀ t ∈ S, x < t ∧ F t = 0) :
    ‖F x‖ * (1 + ∑ t ∈ S, x/t) ≤ K := by
  have xh : (x:ℂ) ∈ half := hx
  induction S using Finset.induction_on generalizing F with
  | empty => simpa using h.2 _ xh
  | @insert a S ha ih =>
    obtain ⟨larger,z⟩ := zero a (mem_insert_self _ _)
    obtain ⟨G,hg,eq⟩ := divide_zero (hx.trans larger) h z
    have rem (t : ℝ) (ht : t ∈ S) : x < t ∧ G t = 0 := by
      obtain ⟨lt,zt⟩ := zero t (mem_insert_of_mem ht)
      have ht' : (t:ℂ) ∈ half := hx.trans lt
      rw [eq _ ht'] at zt
      refine ⟨lt,(mul_eq_zero.mp zt).resolve_left (div_ne_zero ?_ (plus_ne (hx.trans larger) ht'))⟩
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (fun e => ha (e ▸ ht)))
    have pos : 0 ≤ ∑ t ∈ S, x/t :=
      sum_nonneg fun t ht => div_nonneg hx.le (hx.trans (rem t ht).1).le
    rw [sum_insert ha,eq _ xh,norm_mul,mul_comm ‖toDisk a x‖,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (loss hx larger pos) (norm_nonneg _)).trans (ih hg rem)

/-- Arbitrarily far finite windows of zeros, with common upper scale and count. -/
def Windows (F : ℂ → ℂ) (b η : ℝ) : Prop :=
  ∀ T : ℝ, ∃ (R : ℝ) (S : Finset ℝ), 0 < R ∧ η*R ≤ (S.card:ℝ) ∧
    ∀ t ∈ S, T < t ∧ t ≤ b*R ∧ F t = 0

theorem many_zeros (hx : 0 < x) {b η : ℝ} (hb : 0 < b) (h : Windows F b η) (n : ℕ) :
    ∃ S : Finset ℝ, (∀ t ∈ S, x < t ∧ F t = 0) ∧
    (n:ℝ) * (η*x/b) ≤ ∑ t ∈ S, x/t := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨S,hs,bd⟩ := ih
    obtain ⟨T,mt⟩ := S.finite_toSet.bddAbove
    obtain ⟨R,L,hr,count,hl⟩ := h (max x T)
    have dis : Disjoint S L := Finset.disjoint_left.mpr fun t ht ht' =>
      (lt_of_le_of_lt (le_max_right x T) (hl t ht').1).not_ge (mt ht)
    have extra : η*x/b ≤ ∑ t ∈ L, x/t := by
      calc
        _ = (η*R) * (x/(b*R)) := by field_simp
        _ ≤ (L.card:ℝ) * (x/(b*R)) := mul_le_mul_of_nonneg_right count (by positivity)
        _ = ∑ _t ∈ L, x/(b*R) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun t ht => div_le_div_of_nonneg_left hx.le
          (hx.trans (lt_of_le_of_lt (le_max_left _ _) (hl t ht).1)) (hl t ht).2.1
    refine ⟨S ∪ L,?_,?_⟩
    · intro t ht
      rcases mem_union.mp ht with mem|mem
      · exact hs t mem
      exact ⟨lt_of_le_of_lt (le_max_left _ _) (hl t mem).1,(hl t mem).2.2⟩
    rw [sum_union dis,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add bd extra

theorem fixed_centre (h : Bounded K F) {b η : ℝ} (hb : 0 < b) (he : 0 < η)
    (w : Windows F b η) : ∀ z ∈ half, F z = 0 := by
  have real_zero (t : ℝ) (ht : 0 < t) : F t = 0 := by
    by_contra nz
    have pos := norm_pos_iff.mpr nz
    obtain ⟨n,hn⟩ := exists_nat_gt (K / (‖F t‖ * (η*t/b)))
    obtain ⟨S,hs,bd⟩ := many_zeros ht hb w n
    have ub := finite_decay ht S h hs
    have big := (div_lt_iff₀ (by positivity : 0 < ‖F t‖ * (η*t/b))).mp hn
    nlinarith [mul_le_mul_of_nonneg_left bd pos.le]
  have op : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
  have cl : (1:ℂ) ∈ closure ({z | F z = (0:ℂ)} \ {(1:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε he'
    refine ⟨↑(1+ε/2:ℝ),⟨real_zero _ (by positivity),?_⟩,?_⟩
    · change (↑(1+ε/2:ℝ):ℂ) ≠ 1
      rw [← Complex.ofReal_one]
      exact Complex.ofReal_injective.ne (by linarith)
    rw [dist_eq_norm_sub,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  intro z hz
  exact (h.1.analyticOnNhd op).eqOn_of_preconnected_of_mem_closure
    (g := fun _ => (0:ℂ)) analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ half by simp [half]) cl hz

#print axioms loss
#print axioms finite_decay
#print axioms many_zeros
#print axioms fixed_centre
end
end Sampling.Zeros


namespace Sampling.Zeros
open Filter Topology Finset
theorem decay_scale_zeros {K a b η u : ℝ} {F : ℂ → ℂ} (h : Bounded K F)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < η) (hu : 0 < u)
    (Λ : Set ℝ) (hf : ∀ t ∈ Λ, 1 < t → F ↑(u*t) = 0)
    (count : ∀ A : ℝ, ∃ (R : ℝ) (S : Finset ℝ), A < R ∧ η*R ≤ (S.card:ℝ) ∧
       ∀ t ∈ S, t ∈ Λ ∧ a*R ≤ t ∧ t ≤ b*R) :
    ∀ z ∈ half, F z = 0 := by
  apply fixed_centre h (mul_pos hu hb) he
  intro T
  obtain ⟨R,S,hr,hs,hm⟩ := count (max 1 (T/u) / a)
  have big := (div_lt_iff₀ ha).mp hr
  rw [mul_comm R] at big
  have pos : 0 < R := lt_trans (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ha) hr
  let e : ℝ ↪ ℝ := ⟨fun t => u*t, fun _ _ hxy => mul_left_cancel₀ hu.ne' hxy⟩
  refine ⟨R,S.map e,pos,by simpa only [card_map] using hs,?_⟩
  intro s hmem
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hmem
  obtain ⟨tl,lt,gt⟩ := hm t ht
  have h₁ := (lt_of_le_of_lt (le_max_left _ _) big).trans_le lt
  have h₂ := (lt_of_le_of_lt (le_max_right _ _) big).trans_le lt
  change T < u*t ∧ u*t ≤ u*b*R ∧ F ↑(u*t) = 0
  rw [mul_assoc u b,mul_comm u t]
  exact ⟨(div_lt_iff₀ hu).mp h₂,by rw [mul_comm t];exact mul_le_mul_of_nonneg_left gt hu.le,
    by rw [mul_comm t];exact hf t tl h₁⟩
#print axioms decay_scale_zeros
end Sampling.Zeros
end ProofScaleZeros

/-! ## Escaping -/
section ProofEscaping
open Filter Topology Metric Finset
namespace Sampling.Zeros
noncomputable section

theorem compact_zeros {K : Set ℂ} (compact : IsCompact K) (inside : K ⊆ half)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F half) (hn : ∃ z ∈ half, F z ≠ 0) :
    {z | z ∈ K ∧ F z = 0}.Finite := by
  by_contra inf
  obtain ⟨z,hz,acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact
    (show {z | z ∈ K ∧ F z = 0}.Infinite from inf) compact (fun _ h => h.1)
  have op : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
  have limit : ∃ᶠ w in 𝓝[≠] z, F w = 0 :=
    (accPt_iff_frequently_nhdsNE.mp acc).mono (fun _ h => h.2)
  obtain ⟨v,hv,ne⟩ := hn
  exact ne ((hd.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => (0:ℂ)) analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected
    (inside hz) limit hv)

open scoped Classical in
def selected (S : Finset ℂ) (U : Set ℂ) := S.filter (· ∈ U)

def mass (S : ℕ → Finset ℂ) (w : ℕ → ℝ) (U : Set ℂ) (n : ℕ) :=
  w n * (selected (S n) U).card

variable {K : Set ℂ} {S : ℕ → Finset ℂ} {w : ℕ → ℝ}

theorem cover_zeros (pos : ∀ n, 0 < w n)
    (localMass : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ n in atTop, mass S w U n < ε)
    (Z : Finset ℂ) (hz : (Z : Set ℂ) ⊆ K) (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ (Z : Set ℂ) ⊆ U ∧ ∀ᶠ n in atTop, mass S w U n < ε := by
  classical
  induction Z using Finset.induction_on generalizing ε with
  | empty => exact ⟨∅,isOpen_empty,by simp,Eventually.of_forall fun _ => by simp [mass,selected,he]⟩
  | @insert z Z _ ih =>
    obtain ⟨U,op,sub,small⟩ := ih (fun t ht => hz (mem_insert_of_mem ht)) (ε/2) (half_pos he)
    obtain ⟨V,op',mem,small'⟩ := localMass z (hz (mem_insert_self _ _)) (ε/2) (half_pos he)
    refine ⟨U ∪ V,op.union op',?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with e|h
      · exact Or.inr (e.symm ▸ mem)
      exact Or.inl (sub h)
    filter_upwards [small,small'] with n a b
    have le : (selected (S n) (U ∪ V)).card ≤
        (selected (S n) U).card + (selected (S n) V).card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro t ht
      simp only [selected,mem_filter,Set.mem_union,mem_union] at ht ⊢
      exact ht.2.elim (fun hu => Or.inl ⟨ht.1,hu⟩) (fun hv => Or.inr ⟨ht.1,hv⟩)
    have le' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le) (pos n).le
    rw [Nat.cast_add,mul_add] at le'
    exact le'.trans_lt ((add_lt_add a b).trans_eq (add_halves ε))

theorem escaping_centre (compact : IsCompact K) (inside : K ⊆ half)
    (pos : ∀ n, 0 < w n) (sites : ∀ n, (S n : Set ℂ) ⊆ K)
    {η : ℝ} (he : 0 < η) (count : ∀ n, η ≤ w n * (S n).card)
    (localMass : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ n in atTop, mass S w U n < ε)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F half) (f : ℕ → ℂ → ℂ)
    (conv : TendstoUniformlyOn f F atTop K)
    (energy : Tendsto (fun n => ∑ t ∈ S n, w n * ‖f n t‖ ^ 2) atTop (𝓝 0)) :
    ∀ z ∈ half, F z = 0 := by
  classical
  by_contra! hn
  have fin := compact_zeros compact inside hd hn
  obtain ⟨U,op,sub,small⟩ := cover_zeros pos localMass fin.toFinset
    (fun z hz => ((fin.mem_toFinset).mp hz).1) (η/2) (half_pos he)
  let A := fun n => (S n).filter (· ∉ U)
  have lower : ∀ᶠ n in atTop, η/2 < w n * (A n).card := by
    filter_upwards [small] with n b
    have eq : mass S w U n + w n * (A n).card = w n * (S n).card := by
      unfold mass selected A
      rw [← mul_add,← Nat.cast_add,card_filter_add_card_filter_not]
    linarith [count n]
  have ne : (K \ U).Nonempty := by
    obtain ⟨n,h⟩ := lower.exists
    have nn : (A n).Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,card_empty,Nat.cast_zero,mul_zero] at h
      exact h.not_ge (half_pos he).le
    obtain ⟨t,ht⟩ := nn
    exact ⟨t,sites n (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have ct : ContinuousOn (fun z => ‖F z‖) (K \ U) :=
    hd.continuousOn.norm.mono (fun _ hz => inside hz.1)
  obtain ⟨v,hv,mn⟩ := (compact.diff op).exists_isMinOn ne ct
  have nv : 0 < ‖F v‖ := norm_pos_iff.mpr (fun e => hv.2 (sub
    (fin.mem_toFinset.mpr (show v ∈ {z | z ∈ K ∧ F z = 0} from ⟨hv.1,e⟩))))
  let c := ‖F v‖ / 2
  have hc : 0 < c := half_pos nv
  obtain ⟨n,ln,b,unif⟩ := (lower.and ((energy.eventually (gt_mem_nhds
    (show 0 < η/2 * c^2 by positivity))).and (Metric.tendstoUniformlyOn_iff.mp conv c hc))).exists
  apply b.not_ge
  calc
    _ ≤ w n * (A n).card * c^2 := mul_le_mul_of_nonneg_right ln.le (sq_nonneg _)
    _ = ∑ _t ∈ A n, w n * c^2 := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ t ∈ A n, w n * ‖f n t‖ ^ 2 := by
      apply sum_le_sum
      intro t ht
      have tk := sites n (mem_filter.mp ht).1
      have e := unif t tk
      rw [dist_eq_norm] at e
      have lo : ‖F v‖ ≤ ‖F t‖ := mn ⟨tk,(mem_filter.mp ht).2⟩
      have l : c ≤ ‖f n t‖ := by
        have tt := norm_add_le (F t - f n t) (f n t)
        rw [sub_add_cancel] at tt
        unfold c at e ⊢
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le l 2) (pos n).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (pos n).le (sq_nonneg _))

#print axioms compact_zeros
#print axioms cover_zeros
#print axioms escaping_centre
end
end Sampling.Zeros
end ProofEscaping

/-! ## Atoms -/
section ProofAtoms
open Filter Topology
namespace Sampling.Zeros
noncomputable section
variable {J : Type*}

/-- If all moments of a finite atomic measure on [0,1] vanish,
every uniquely labelled node, even a limit point of others, has zero weight. -/
theorem atom_zero (x : J → ℝ) (c : J → ℂ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (sm : Summable (fun i => ‖c i‖))
    (mom : ∀ m : ℕ, HasSum (fun i => c i * (x i : ℂ)^m) 0)
    (j : J) (unique : ∀ i, x i = x j → i = j) : c j = 0 := by
  classical
  let p := fun i => 1 - (x i - x j)^2
  have zero (n m : ℕ) : HasSum (fun i => c i * (p i:ℂ)^n * (x i:ℂ)^m) 0 := by
    induction n generalizing m with
    | zero => simpa using mom m
    | succ n ih =>
      have h := (((ih m).mul_right (1-(x j:ℂ)^2)).add
        ((ih (m+1)).mul_right (2*(x j:ℂ)))).sub (ih (m+2))
      simp only [zero_mul,add_zero,sub_zero] at h
      convert h using 1
      funext i
      simp only [p,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
      ring
  have lo (i : J) : 0 ≤ p i := by
    have a := hx i
    have b := hx j
    unfold p
    nlinarith [mul_nonneg (show 0 ≤ 1-(x i-x j) by linarith [a.2,b.1])
      (show 0 ≤ 1+(x i-x j) by linarith [a.1,b.2])]
  have up (i : J) : p i ≤ 1 := sub_le_self _ (sq_nonneg _)
  have t : Tendsto (fun n : ℕ => ∑' i, c i * (p i:ℂ)^n) atTop
      (𝓝 (∑' i, if i = j then c j else 0)) := by
    refine tendsto_tsum_of_dominated_convergence sm ?_ (Eventually.of_forall ?_)
    · intro i
      by_cases e : i = j
      · subst i
        simp [p]
      have lt : p i < 1 := sub_lt_self _ (sq_pos_of_ne_zero
        (sub_ne_zero.mpr (fun eq => e (unique i eq))))
      have le : ‖(p i:ℂ)‖ < 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo i)]
        exact lt
      rw [if_neg e]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one le).const_mul (c i)
    intro n i
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lo i)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (lo i) (up i))
  have z (n : ℕ) : ∑' i, c i * (p i:ℂ)^n = 0 := by simpa using (zero n 0).tsum_eq
  have one : (∑' i, if i = j then c j else 0) = c j := by
    rw [tsum_eq_single j (fun i hi => by simp [hi]),if_pos rfl]
  rw [one] at t
  exact tendsto_nhds_unique t
    (show Tendsto (fun n : ℕ => ∑' i, c i * (p i:ℂ)^n) atTop (𝓝 0) from
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (z n).symm))

/-- The nonzero central coefficient forbids identically vanishing Laplace data. -/
theorem surviving_rate (r : J → ℝ) (a : J → ℂ) (j : J)
    (hr : ∀ i, 0 ≤ r i) (unique : ∀ i, r i = r j → i = j) (nz : a j ≠ 0)
    (sm : Summable (fun i => ‖a i * (Real.exp (-r i) : ℂ)‖))
    (F : ℂ → ℂ)
    (eval : ∀ n : ℕ, HasSum (fun i => a i * Complex.exp (-↑(r i) * ((n:ℂ)+1))) (F ((n:ℂ)+1))) :
    ∃ z : ℂ, 0 < z.re ∧ F z ≠ 0 := by
  by_contra! bad
  have val (n : ℕ) : F ((n:ℂ)+1) = 0 := bad _ (by simp;positivity)
  have mom (n : ℕ) : HasSum (fun i => a i * (Real.exp (-r i):ℂ) *
      (Real.exp (-r i):ℂ)^n) 0 := by
    rw [← val n]
    convert eval n using 1
    funext i
    rw [Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_nat_mul,
      mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have zero := atom_zero (fun i => Real.exp (-r i)) _
    (fun i => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hr i))⟩)
    sm mom j (fun i e => unique _ (neg_injective (Real.exp_injective e)))
  exact mul_ne_zero nz (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') zero

#print axioms atom_zero
#print axioms surviving_rate
end
end Sampling.Zeros
end ProofAtoms
