import Progress
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp 

/-! Consequences for bounded sources and noisy burst data.
The main definitions and their proofs are in Progress.lean. -/

section ProofUniversal
open Filter Topology Finset
open scoped BoundedContinuousFunction
namespace Sampling.Filters
noncomputable section
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem bounded_observation {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) (x : ℕ → X) (u : ℕ →ᵇ W)
    (step : ∀ n, x (n+1) = A (x n) + B (u n)) :
    ∃ y : ℕ →ᵇ Y, ∀ j, y j = C (x j) := by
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
  exact ⟨y,fun _ => rfl⟩

variable [CompleteSpace W]

/-- One decoder serves every bounded input, with a uniform perturbation estimate. -/
def Universal (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : (ℕ →ᵇ Y) →L[ℂ] (ℕ →ᵇ W)) (K : ℝ) : Prop :=
  ∀ (u : ℕ →ᵇ W) (x : ℕ → X), (∀ n, x (n+1) = A (x n) + B (u n)) →
    ∃ y : ℕ →ᵇ Y, (∀ j, y j = C (x j)) ∧ D y = u ∧
      ∀ z, ‖D z - u‖ ≤ K * ‖z-y‖

theorem universal_iff {N : ℕ} (hN : 0 < N) {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {K : ℝ} (hk : 0 ≤ K) :
    (∃ D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Exact N A B C D) ↔
    (∃ D : (ℕ →ᵇ Y) →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Universal A B C D K ∧
      ∀ (P : ℕ) (y : ℕ →ᵇ Y), y ∈ periodicData ℂ P Y → D y ∈ periodicData ℂ P W) := by
  constructor
  · intro good
    obtain ⟨L,h,eq⟩ := (one_sided_iff hN ha B C hk).mp good
    let D := allRows (extendRow h)
    have bd : ‖D‖ ≤ K := by
      apply ContinuousLinearMap.opNorm_le_bound _ hk
      intro y
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro n
      change ‖∑' j, L j (y (n+j))‖ ≤ K * ‖y‖
      by_cases hy : y = 0
      · simp [hy]
      rw [mul_comm]
      exact (row_convergence h _ (norm_pos_iff.mpr hy) (fun j => y.norm_coe_le_norm (n+j))).2
    refine ⟨D,bd,?_,fun _ y hy => preserves_profile h y hy⟩
    intro u x step
    obtain ⟨y,hy⟩ := bounded_observation ha B C x u step
    have exactD : D y = u := by
      ext n
      change (∑' j, L j (y (n+j))) = u n
      simp_rw [hy]
      exact (stable_filter h ha B C eq.1 eq.2 x u step n).tsum_eq
    refine ⟨y,hy,exactD,?_⟩
    intro z
    rw [← exactD,← map_sub]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  rintro ⟨D,bd,good,_⟩
  refine ⟨D.comp (periodicData ℂ N Y).subtypeL,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hk
    intro y
    exact (D.le_opNorm y.val).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  intro u hu x step
  obtain ⟨y,hy⟩ := observation_record ha B C hN x u hu step
  obtain ⟨z,hz,hD,_⟩ := good u x step
  have ze : y.val = z := by ext n;rw [hy,hz]
  exact ⟨y,hy,show D y.val = u by rw [ze,hD]⟩

theorem period_independent {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y) {K : ℝ} (hk : 0 ≤ K) :
    (∃ D : periodicData ℂ N Y →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Exact N A B C D) ↔
    (∃ D : periodicData ℂ P Y →L[ℂ] (ℕ →ᵇ W), ‖D‖ ≤ K ∧ Exact P A B C D) :=
  (universal_iff hN ha B C hk).trans (universal_iff hP ha B C hk).symm

#print axioms bounded_observation
#print axioms universal_iff
#print axioms period_independent
end
end Sampling.Filters
end ProofUniversal

section ProofNoise
open Filter Topology MeasureTheory
namespace Sampling.Bins
noncomputable section
variable {l r τ : ℝ}

theorem node_unit (l r t : ℝ) : ‖node l r t‖ = 1 := by
  unfold node
  rw [← mul_assoc,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I]

/-- Normalize the ratio, including a valid choice at the origin. -/
def nearest (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem nearest_unit (z : ℂ) : ‖nearest z‖ = 1 := by
  by_cases hz : z = 0
  · simp [nearest,hz]
  simp [nearest,hz]

theorem nearest_bound (z w : ℂ) (hw : ‖w‖ = 1) :
    ‖nearest z - w‖ ≤ 2 * ‖z-w‖ := by
  have opt : ‖nearest z - z‖ ≤ ‖z-w‖ := by
    by_cases hz : z = 0
    · simp [hz,nearest,hw]
    have eq : nearest z - z = nearest z * (↑(1-‖z‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one,nearest,if_neg hz,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
    rw [eq,norm_mul,nearest_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,← hw]
    exact abs_norm_sub_norm_le _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith)

theorem chord (θ : ℝ) :
    ‖Complex.exp ((θ:ℂ)*Complex.I) - 1‖ = 2 * |Real.sin (θ/2)| := by
  let u := ((↑(θ/2:ℝ):ℂ) * Complex.I)
  have eq : Complex.exp ((θ:ℂ)*Complex.I) - 1 =
      Complex.exp u * (2 * (↑(Real.sin (θ/2)) : ℂ) * Complex.I) := by
    have e : 2 * (↑(Real.sin (θ/2)) : ℂ) * Complex.I =
        Complex.exp u - Complex.exp (-u) := by
      unfold u
      rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
        Complex.ofReal_sin]
      ring
    rw [e,mul_sub,← Complex.exp_add,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    congr 2
    dsimp [u]
    push_cast
    ring
  rw [eq,norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem circular_error {β : ℝ} (hβ : 0 < β) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ u : ℝ, |u| ≤ β/2 ∧ w = z * Complex.exp ((↑(-2*Real.pi*u/β:ℝ):ℂ) * Complex.I) ∧
      |u| ≤ β * ‖w-z‖ / 4 := by
  let θ := Complex.arg (w/z)
  let u := -β*θ/(2*Real.pi)
  have pi := Real.pi_pos
  have z0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hwz := Complex.norm_mul_exp_arg_mul_I (w/z)
  rw [norm_div,hw,hz,div_one,Complex.ofReal_one,one_mul] at hwz
  have eq : w = z * Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [show Complex.exp ((θ:ℂ)*Complex.I) = w/z from hwz,mul_div_cancel₀ _ z0]
  have abs : |u| = β*|θ|/(2*Real.pi) := by
    simp only [u,abs_div,abs_mul,abs_neg,abs_of_pos hβ,abs_of_pos pi,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
  refine ⟨u,?_,?_,?_⟩
  · rw [abs,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht hβ.le]
  · rw [show -2*Real.pi*u/β = θ by unfold u;field_simp]
    exact eq
  have ec : ‖w-z‖ = 2 * |Real.sin (θ/2)| := by
    rw [eq,← mul_sub_one,norm_mul,hz,one_mul,chord]
  have sin := Real.mul_abs_le_abs_sin (x := θ/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at sin
  rw [abs,ec]
  calc
    _ = β * (2 * (2/Real.pi * (|θ|/2))) / 4 := by field_simp;ring
    _ ≤ _ := by gcongr

theorem one_moment_error (ht : τ ∈ Set.Ioc l r) (a : ℂ) (b f e : ℝ → ℂ)
    (db : Drift l r b (fun t => f t + e t)) (hf : IntervalIntegrable f volume l r)
    (he : IntervalIntegrable e volume l r) (c : ℂ) {ρ : ℝ}
    (osc : ∀ t ∈ Set.Ioc l r, ‖e t - c‖ ≤ ρ) (n : ℕ) :
    ‖sample l r (n+1) (state {()} (fun _ => τ) (fun _ => a) b) f -
       a * node l r τ ^ (n+1)‖ ≤ ρ * (r-l) := by
  have lr := ht.1.trans_le ht.2
  rw [residual_sample lr {()} (fun _ => τ) (fun _ => a) b f e (fun _ _ => ht) db hf he,
    Finset.sum_singleton,add_sub_cancel_left]
  have hc : Continuous (harmonic l r (n+1)) :=
    continuous_iff_continuousAt.mpr fun t => (harmonic_deriv _ _).continuousAt
  have eq : (∫ x in l..r, harmonic l r (n+1) x * (e x - c)) =
      ∫ x in l..r, harmonic l r (n+1) x * e x := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (he.continuousOn_mul hc.continuousOn)
      ((hc.intervalIntegrable l r).mul_const c),intervalIntegral.integral_mul_const,
      harmonic_zero lr,zero_mul,sub_zero]
  rw [← eq,← abs_of_pos (sub_pos.mpr lr)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht'
  rw [norm_mul,harmonic,norm_pow,node_unit,one_pow,one_mul]
  exact osc t (by simpa only [Set.uIoc_of_le lr.le] using ht')

#print axioms node_unit
#print axioms nearest_unit
#print axioms nearest_bound
#print axioms chord
#print axioms circular_error
#print axioms one_moment_error
end
end Sampling.Bins

namespace Sampling.Bins
open MeasureTheory
noncomputable section
/-- From an integrated drift, oscillation budget and two rounded readings
to a certified circular time error and an amplitude error. -/
theorem single_noisy_bin {l r τ : ℝ} (ht : τ ∈ Set.Ioc l r) (a : ℂ) (b f e : ℝ → ℂ)
    (db : Drift l r b (fun t => f t + e t)) (hf : IntervalIntegrable f volume l r)
    (he : IntervalIntegrable e volume l r) (c : ℂ) {ρ σ ε : ℝ}
    (osc : ∀ t ∈ Set.Ioc l r, ‖e t - c‖ ≤ ρ)
    (budget : σ + ρ*(r-l) ≤ ε) (sig : ε < ‖a‖)
    (m : ℕ → ℂ) (err : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖m k - sample l r k (state {()} (fun _ => τ) (fun _ => a) b) f‖ ≤ σ) :
    let w := nearest (m 2 / m 1)
    m 1 ≠ 0 ∧ ‖w - node l r τ‖ ≤ 4*ε/(‖a‖-ε) ∧
      ‖m 1/w - a‖ ≤ ε + ‖a‖ * ‖w - node l r τ‖ ∧
      ∃ u : ℝ, |u| ≤ (r-l)/2 ∧ w = node l r (τ+u) ∧
        |u| ≤ (r-l)*‖w - node l r τ‖/4 := by
  let z := node l r τ
  have hz : ‖z‖ = 1 := node_unit _ _ _
  have close (n : ℕ) (hn : n+1 ≤ 2) : ‖m (n+1) - a * z^(n+1)‖ ≤ ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (err _ (by omega) hn)
      (one_moment_error ht a b f e db hf he c osc n)).trans budget)
  have h₁ : ‖m 1 - a*z‖ ≤ ε := by simpa using close 0 (by decide)
  have h₂ : ‖m 2 - a*z*z‖ ≤ ε := by simpa [pow_two,mul_assoc] using close 1 (by decide)
  obtain ⟨h0,ratio⟩ := moment_ratio a z (m 1) (m 2) hz h₁ h₂ sig
  let w := nearest (m 2/m 1)
  have hw : ‖w‖ = 1 := nearest_unit _
  have wn : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  refine ⟨h0,?_,?_,?_⟩
  · apply (nearest_bound _ _ hz).trans
    apply (mul_le_mul_of_nonneg_left ratio (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by ring)
  · change ‖m 1/w - a‖ ≤ ε + ‖a‖ * ‖w-z‖
    rw [div_sub' wn,norm_div,hw,div_one,mul_comm w a]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a*z) _).trans
    rw [← mul_sub,norm_mul,norm_sub_rev z w]
    exact add_le_add h₁ le_rfl
  have lr := ht.1.trans_le ht.2
  obtain ⟨u,hu,eq,bd⟩ := circular_error (sub_pos.mpr lr) z w hz hw
  refine ⟨u,hu,?_,bd⟩
  change w = node l r (τ+u)
  rw [eq]
  unfold z node
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
#print axioms single_noisy_bin
end
end Sampling.Bins
end ProofNoise

section FromMild
open MeasureTheory Set Filter
namespace Sampling.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r u t : ℝ}

/-- A sensor and its weak infinitesimal derivative at zero. Values at
negative time can be filled with T(0). The bound is local in time. -/
structure Sensor (T : ℝ → X →L[ℂ] X) (g q : X →L[ℂ] ℂ) : Prop where
  start : ∀ x, T 0 x = x
  law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, T (s+t) x = T s (T t x)
  joint : Continuous (fun p : ℝ × X => T p.1 p.2)
  bounded : ∀ b : ℝ, ∃ M : ℝ, ∀ t : ℝ, |t| ≤ b → ∀ x, ‖T t x‖ ≤ M * ‖x‖
  test : ∀ x, HasDerivWithinAt (fun h => g (T h x)) (q x) (Ici 0) 0

theorem orbit (h : Sensor T g q) (x : X) (u : ℝ) :
    Continuous (fun v => T (v-u) x) :=
  h.joint.comp ((continuous_id.sub continuous_const).prodMk continuous_const)

theorem integrated_orbit (h : Sensor T g q) (x : X) (le : u ≤ t) :
    (∫ v in u..t, q (T (v-u) x)) = g (T (t-u) x) - g x := by
  have der (s : ℝ) (hs : s ∈ Ioo u t) :
      HasDerivWithinAt (fun v => g (T (v-u) x)) (q (T (s-u) x)) (Ioi s) s := by
    have shift : MapsTo (fun v : ℝ => v-s) (Ioi s) (Ici 0) :=
      fun v hv => show 0 ≤ v-s from sub_nonneg.mpr (le_of_lt (show s < v from hv))
    have hh := (h.test (T (s-u) x)).scomp_of_eq s
      ((hasDerivAt_id' s).sub_const s).hasDerivWithinAt shift (sub_self s).symm
    rw [one_smul] at hh
    apply hh.congr
    · intro v hv
      change g (T (v-u) x) = g (T (v-s) (T (s-u) x))
      rw [← h.law _ _ (sub_nonneg.mpr (le_of_lt hv)) (sub_nonneg.mpr hs.1.le),sub_add_sub_cancel]
    · simp [h.start]
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le le
      (g.continuous.comp (orbit h x u)).continuousOn der
      ((q.continuous.comp (orbit h x u)).intervalIntegrable u t)]
  simp [h.start]

def response (T : ℝ → X →L[ℂ] X) (l : ℝ) (η : ℝ → X) (v : ℝ) :=
  ∫ w in l..v, T (v-w) (η w)

variable {η : ℝ → X}


theorem transported (h : Sensor T g q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ} {y : Ω → X} (ha : AEStronglyMeasurable a μ)
    (hy : Integrable y μ) {b : ℝ} (bd : ∀ᵐ i ∂μ, |a i| ≤ b) :
    Integrable (fun i => T (a i) (y i)) μ := by
  obtain ⟨M,hM⟩ := h.bounded b
  exact (hy.norm.const_mul M).mono'
    (h.joint.comp_aestronglyMeasurable (ha.prodMk hy.aestronglyMeasurable))
    (bd.mono fun i hi => hM _ hi _)

theorem column (h : Sensor T g q) (le : l ≤ t) (hi : IntervalIntegrable η volume l t) :
    IntervalIntegrable (fun u => T (t-u) (η u)) volume l t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le] at hi ⊢
  refine transported h (continuous_const.sub continuous_id).aestronglyMeasurable hi (b := t-l) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
  exact abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩

def jump (T : ℝ → X →L[ℂ] X) (u : ℝ) (x : X) (v : ℝ) : X :=
  if u ≤ v then T (v-u) x else 0

theorem jump_int (h : Sensor T g q) (x : X) (u : ℝ) (le : l ≤ t) :
    IntervalIntegrable (jump T u x) volume l t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp
    ((orbit h x u).intervalIntegrable l t)).indicator measurableSet_Ici

theorem jump_eq (h : Sensor T g q) (x : X) (le : l ≤ t) (hu : l < u) :
    (∫ v in l..t, q (jump T u x v)) =
      g (jump T u x t) - (if u ≤ t then g x else 0) := by
  have eq : (fun v => q (jump T u x v)) =
      (Ici u).indicator (fun v => q (T (v-u) x)) := by
    ext v
    simp [jump,Set.indicator,apply_ite q]
  by_cases ht : u ≤ t
  · have e : Ici u ∩ Ioc l t = Icc u t := by
      ext v
      exact ⟨fun hv => ⟨hv.1,hv.2.2⟩, fun hv => ⟨hv.1,hu.trans_le hv.1,hv.2⟩⟩
    rw [intervalIntegral.integral_of_le le, eq, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,e,← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le ht,integrated_orbit h x ht,jump,if_pos ht,if_pos ht]
  have hz : (∫ v in l..t, q (jump T u x v)) = ∫ _v in l..t, (0:ℂ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le le] at hv
    simp [jump,show ¬u ≤ v from fun e => ht (e.trans hv.2)]
  rw [hz]
  simp [jump,ht]

theorem triangle_int (h : Sensor T g q) (le : l ≤ t) (hi : IntervalIntegrable η volume l t) :
    let μ := volume.restrict (Ioc l t)
    Integrable (fun p : ℝ × ℝ => jump T p.2 (η p.2) p.1) (μ.prod μ) := by
  intro μ
  have he : Integrable η μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp hi
  have hh : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, |p.1 - p.2| ≤ t-l := by
    unfold μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ := volume.prod volume)
      (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact abs_le.mpr ⟨by linarith [hp.2.2,hp.1.1],by linarith [hp.1.2,hp.2.1]⟩
  exact (transported h (continuous_fst.sub continuous_snd).aestronglyMeasurable
    (he.comp_snd μ) hh).indicator (measurableSet_le measurable_snd measurable_fst)

variable [CompleteSpace X]
theorem convolution (h : Sensor T g q) (le : l ≤ t) (hi : IntervalIntegrable η volume l t) :
    IntervalIntegrable (response T l η) volume l t ∧
    (∫ v in l..t, q (response T l η v)) =
      g (response T l η t) - ∫ u in l..t, g (η u) := by
  let μ := volume.restrict (Ioc l t)
  let k := fun v u : ℝ => jump T u (η u) v
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := triangle_int h le hi
  have row : (fun v => ∫ u, k v u ∂μ) =ᵐ[μ] response T l η := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    change (∫ u in Ioc l t, {u | u ≤ v}.indicator (fun z => T (v-z) (η z)) u) =
      ∫ w in l..v, T (v-w) (η w)
    rw [← intervalIntegral.integral_of_le le, intervalIntegral.integral_indicator ⟨hv.1.le,hv.2⟩]
  have ir := hk.integral_prod_left.congr row
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le le).mpr ir,?_⟩
  have col : Integrable (fun u => T (t-u) (η u)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp (column h le hi)
  have he : Integrable η μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp hi
  rw [intervalIntegral.integral_of_le le,intervalIntegral.integral_of_le le]
  change (∫ v, q (response T l η v) ∂μ) = g (∫ u in l..t, T (t-u) (η u)) - ∫ u, g (η u) ∂μ
  rw [intervalIntegral.integral_of_le le]
  have rev : Integrable (fun u => ∫ v, k v u ∂μ) μ := hk.integral_prod_right
  rw [q.integral_comp_comm ir,← g.integral_comp_comm col, ← integral_sub (g.integrable_comp col)
    (g.integrable_comp he),← integral_congr_ae row, integral_integral_swap hk,
    ← q.integral_comp_comm rev]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
  have hk' : Integrable (jump T u (η u)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp (jump_int h (η u) u le)
  change q (∫ v, jump T u (η u) v ∂μ) = _
  rw [← q.integral_comp_comm hk',show μ = volume.restrict (Ioc l t) from rfl,
    ← intervalIntegral.integral_of_le le,jump_eq h _ le hu.1,jump,if_pos hu.2,if_pos hu.2]

#print axioms orbit
#print axioms integrated_orbit
#print axioms transported
#print axioms column
#print axioms jump_int
#print axioms jump_eq
#print axioms triangle_int
#print axioms convolution
end
end Sampling.Mild
end FromMild

section FromPathwise
open MeasureTheory Set
namespace Sampling.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r τ : ℝ} {η : ℝ → X}

def path (T : ℝ → X →L[ℂ] X) (l : ℝ) (η : ℝ → X) (x d : X) (τ v : ℝ) :=
  T (v-l) x + response T l η v + jump T τ d v

theorem readings (h : Sensor T g q) (x d : X) (τ : ℝ)
    (le : l ≤ r) (hi : IntervalIntegrable η volume l r) (f : X →L[ℂ] ℂ) :
    IntervalIntegrable (fun v => f (path T l η x d τ v)) volume l r := by
  have h1 := ((orbit h x l).intervalIntegrable l r).add (convolution h le hi).1
  have h2 : IntervalIntegrable (path T l η x d τ) volume l r := h1.add (jump_int h d τ le)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le] at h2 ⊢
  exact f.integrable_comp h2

theorem drift (h : Sensor T g q) (x d : X) (ht : τ ∈ Ioc l r)
    (hi : IntervalIntegrable η volume l r) :
    let y := path T l η x d τ
    ∃ b : ℝ → ℂ, (fun v => g (y v)) =
      Bins.state {()} (fun _ => τ) (fun _ => g d) b ∧
      Bins.Drift l r b (fun v => q (y v) + g (η v)) := by
  intro y
  let b := fun v => g (y v) - if τ ≤ v then g d else 0
  refine ⟨b,?_,?_⟩
  · ext v
    simp [b,Bins.state]
  have lr := ht.1.le.trans ht.2
  have start : b l = g x := by simp [b,y,path,response,jump,ht.1.not_ge,h.start]
  intro t hv
  have sub := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hv)
  rw [uIcc_of_le lr] at hv
  have le := hv.1
  have int (f : ℝ → X) (p : X →L[ℂ] ℂ) (hf : IntervalIntegrable f volume l t) :
      IntervalIntegrable (fun v => p (f v)) volume l t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le] at hf ⊢
    exact p.integrable_comp hf
  obtain ⟨ic,ec⟩ := convolution h le sub
  have ia := int _ q ((orbit h x l).intervalIntegrable l t)
  have ib := int _ q ic
  have ij := int _ q (jump_int h d τ le)
  have ie := int _ g sub
  rw [start]
  change g (y t) - (if τ ≤ t then g d else 0) = _
  simp only [y,path,map_add]
  rw [intervalIntegral.integral_add ((ia.add ib).add ij) ie,
    intervalIntegral.integral_add (ia.add ib) ij,intervalIntegral.integral_add ia ib,
    integrated_orbit h x le,ec,jump_eq h d le ht.1]
  abel

theorem continuous_input (h : Sensor T g q) (x : X) (lr : l ≤ r)
    (hi : IntervalIntegrable η volume l r) :
    Bins.Drift l r (fun t => g (T (t-l) x + response T l η t))
      (fun v => q (T (v-l) x + response T l η v) + g (η v)) := by
  intro t hv
  have sub := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hv)
  rw [uIcc_of_le lr] at hv
  have le := hv.1
  obtain ⟨ic,ec⟩ := convolution h le sub
  have ib : IntervalIntegrable (fun v => q (response T l η v)) volume l t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le] at ic ⊢
    exact q.integrable_comp ic
  have ie : IntervalIntegrable (fun v => g (η v)) volume l t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le] at sub ⊢
    exact g.integrable_comp sub
  have ia : IntervalIntegrable (fun v => q (T (v-l) x)) volume l t := (q.continuous.comp (orbit h x l)).intervalIntegrable l t (μ := volume)
  have zero : response T l η l = 0 := by simp [response]
  simp only [map_add,sub_self,h.start,zero,add_zero]
  rw [intervalIntegral.integral_add (ia.add ib) ie,intervalIntegral.integral_add ia ib,
    integrated_orbit h x le,ec]
  abel
#print axioms readings
#print axioms drift
#print axioms continuous_input
end
end Sampling.Mild
end FromPathwise

section FromMildRates
open MeasureTheory Set
namespace Sampling.Mild
noncomputable section
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [Fintype J] {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r δ : ℝ}

def track (T : ℝ → X →L[ℂ] X) (l : ℝ) (η : ℝ → X) (x : X) (t : ℝ) :=
  T (t-l) x + response T l η t

/-- The model restricts only the projection of the forcing on this bin. -/
def Model (g : X →L[ℂ] ℂ) (l r δ : ℝ) (m s : ℕ) (α : J → ℂ)
    (S : Finset ℝ) (a : ℝ → J → ℂ) (η : ℝ → X) : Prop :=
  S.card ≤ s ∧ (∀ t ∈ S, l+δ ≤ t ∧ t ≤ r-δ) ∧ (∀ t, t ∈ S ↔ a t ≠ 0) ∧
    IntervalIntegrable η volume l r ∧
    ∃ (p : Polynomial ℂ) (old : J → ℂ), (p = 0 ∨ p.natDegree < m) ∧
      ∀ᵐ t ∂volume, t ∈ Ioc l r → g (η t) = Tails.forcing S id α l (Tails.polynomialJet p) old a t

theorem projected_train (h : Sensor T g q) (lr : l ≤ r) {m s : ℕ} {α : J → ℂ}
    {S : Finset ℝ} {a : ℝ → J → ℂ} {η : ℝ → X} (x : X)
    (model : Model g l r δ m s α S a η) :
    Tails.Train l r δ m s α S a (g ∘ track T l η x) (q ∘ track T l η x) := by
  obtain ⟨size,times,supp,hi,p,old,deg,force⟩ := model
  refine ⟨size,times,supp,Tails.polynomial_background deg S α a old _ _ ?_ ?_⟩
  · have ht : IntervalIntegrable (track T l η x) volume l r :=
      ((orbit h x l).intervalIntegrable l r).add (convolution h lr hi).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le lr] at ht ⊢
    exact q.integrable_comp ht
  intro t hv
  refine (continuous_input h x lr hi t hv).trans ?_
  rw [uIcc_of_le lr] at hv
  rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
    ae_restrict_of_ae force] with v hv' vf
  exact congrArg (fun z => q (track T l η x v) + z) (vf ⟨hv'.1,hv'.2.trans hv.2⟩)

/-- The same tests work for every integrable forcing of the specified form
and two unrelated starting states. The observations are of vector mild solutions. -/
theorem rates [DecidableEq J] [Nonempty J] (h : Sensor T g q)
    (hd : 0 < δ) (hm : 2*δ ≤ r-l) (m s : ℕ) (α : J → ℂ) (ha : Function.Injective α) :
    ∃ U : ℕ → Tails.Jet, (∀ n, Tails.Local l r δ n (U n)) ∧
      ∀ (S P : Finset ℝ) (a b : ℝ → J → ℂ) (η ν : ℝ → X) (x y : X),
        Model g l r δ m s α S a η → Model g l r δ m s α P b ν →
        (∀ n < 2*s*Fintype.card J,
          Tails.measure l r m α (U n) (g ∘ track T l η x) (q ∘ track T l η x) =
          Tails.measure l r m α (U n) (g ∘ track T l ν y) (q ∘ track T l ν y)) →
        S = P ∧ a = b := by
  obtain ⟨U,hU,hu⟩ := Tails.unknown_times hd hm m s α ha
  have lr : l ≤ r := by linarith
  refine ⟨U,hU,?_⟩
  intro S P a b η ν x y hi hj eq
  exact hu S P a b _ _ _ _ (projected_train h lr x hi) (projected_train h lr y hj) eq

#print axioms projected_train
#print axioms rates
end
end Sampling.Mild
end FromMildRates

section FromUnwrap
open MeasureTheory Set
namespace Sampling.Bins
noncomputable section
variable {l r τ : ℝ}

/-- Half-open representative of a measured phase, with phase 1 assigned to r. -/
def unroll (l r : ℝ) (w : ℂ) : ℝ :=
  let u := -(r-l)*w.arg/(2*Real.pi)
  if 0 < u then l+u else r+u

theorem unroll_spec (lr : l < r) (w : ℂ) (hw : ‖w‖ = 1) :
    unroll l r w ∈ Ioc l r ∧ node l r (unroll l r w) = w := by
  let u := -(r-l)*w.arg/(2*Real.pi)
  have hp := Real.pi_pos
  have hr := sub_pos.mpr lr
  have hu : |u| ≤ (r-l)/2 := by
    rw [show |u| = (r-l)*|w.arg|/(2*Real.pi) by
      simp only [u,abs_div,abs_mul,abs_neg,abs_of_pos hr,abs_of_pos hp,
        abs_of_pos (by norm_num : (0:ℝ) < 2)],div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) hr.le]
  have he := Complex.norm_mul_exp_arg_mul_I w
  rw [hw,Complex.ofReal_one,one_mul] at he
  have h0 : node l r (l+u) = w := by
    unfold node
    apply Eq.trans _ he
    have num : (l-(l+u))/(r-l) * (2*Real.pi) = w.arg := by
      unfold u
      field_simp
      ring
    congr 1
    rw [← mul_assoc]
    congr 1
    exact_mod_cast num
  have h1 : node l r (r+u) = node l r (l+u) := by
    have a : (l-(r+u))/(r-l) = (l-(l+u))/(r-l)-1 := by field_simp; ring
    unfold node
    rw [a,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,
      Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  change (if 0 < u then l+u else r+u) ∈ Ioc l r ∧ node l r (if 0 < u then l+u else r+u) = w
  split
  · exact ⟨⟨by linarith, by linarith⟩,h0⟩
  · exact ⟨⟨by linarith, by linarith⟩,h1.trans h0⟩

theorem unroll_bound (lr : l < r) {w : ℂ} (hw : ‖w‖ = 1)
    {u d : ℝ} (eq : w = node l r (τ+u)) (hu : |u| ≤ d)
    (left : l+d < τ) (right : τ+d ≤ r) : |unroll l r w - τ| ≤ d := by
  obtain ⟨hi,hn⟩ := unroll_spec lr w hw
  have h' : τ+u ∈ Ioc l r := ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  rw [node_injective lr hi h' (hn.trans eq),add_sub_cancel_left]
  exact hu

def cost (l r : ℝ) (n : ℕ) (δ γ : ℝ) :=
  2*δ + (‖velocity l r n‖*δ+γ)*(r-l)

theorem sample_error (lr : l ≤ r) (n : ℕ) {z f Z F : ℝ → ℂ} {δ γ : ℝ}
    (iz : IntervalIntegrable z volume l r) (if' : IntervalIntegrable f volume l r)
    (iZ : IntervalIntegrable Z volume l r) (iF : IntervalIntegrable F volume l r)
    (hz : ∀ v ∈ Icc l r, ‖Z v - z v‖ ≤ δ)
    (hf : ∀ v ∈ Ioc l r, ‖F v - f v‖ ≤ γ) :
    ‖sample l r n Z F - sample l r n z f‖ ≤ cost l r n δ γ := by
  let k := harmonic l r n
  let a := velocity l r n
  let W := fun (u v : ℝ → ℂ) t => k t * a * u t + k t * v t
  have hc : Continuous k :=
    continuous_iff_continuousAt.mpr fun v => (harmonic_deriv n v).continuousAt
  have int {u v : ℝ → ℂ} (iu : IntervalIntegrable u volume l r) (iv : IntervalIntegrable v volume l r) :
      IntervalIntegrable (W u v) volume l r :=
    (iu.continuousOn_mul (hc.mul continuous_const).continuousOn).add
      (iv.continuousOn_mul hc.continuousOn)
  have decomp : sample l r n Z F - sample l r n z f =
      (Z r-z r) - (Z l-z l) - ∫ v in l..r, (W Z F v - W z f v) := by
    rw [intervalIntegral.integral_sub (int iZ iF) (int iz if')]
    unfold sample W k a
    abel
  rw [decomp,cost]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    rw [two_mul]
    exact add_le_add (hz r ⟨lr,le_rfl⟩) (hz l ⟨le_rfl,lr⟩)
  rw [← abs_of_nonneg (sub_nonneg.mpr lr)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [uIoc_of_le lr] at hv
  have unit : ‖k v‖ = 1 := by rw [show k v = node l r v ^ n from rfl,norm_pow,node_unit,one_pow]
  unfold W
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,unit,one_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz v ⟨hv.1.le,hv.2⟩) (norm_nonneg _)) (hf v hv)

#print axioms unroll_spec
#print axioms unroll_bound
#print axioms sample_error
end
end Sampling.Bins
end FromUnwrap

section FromPosterior
open MeasureTheory Set
namespace Sampling.Bins
noncomputable section
variable {l r τ : ℝ}

/-- A certificate whose numerical bounds only use observations. -/
theorem observed_ratio {a z p s : ℂ} {ε : ℝ} (hz : ‖z‖ = 1)
    (h₁ : ‖p - a*z‖ ≤ ε) (h₂ : ‖s - a*z^2‖ ≤ ε) (hp : p ≠ 0) :
    let w := nearest (s/p)
    ‖w-z‖ ≤ 4*ε/‖p‖ ∧ ‖p/w-a‖ ≤ 5*ε := by
  let w := nearest (s/p)
  have hw := nearest_unit (s/p)
  have nw : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have np := norm_pos_iff.mpr hp
  have est : ‖s-z*p‖ ≤ ε+ε := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a*z^2) _).trans
    apply add_le_add h₂
    rw [show a*z^2-z*p = z*(a*z-p) by ring,norm_mul,hz,one_mul,norm_sub_rev]
    exact h₁
  have chord_est : ‖w-z‖ ≤ 4*ε/‖p‖ := by
    apply (nearest_bound (s/p) z hz).trans
    rw [div_sub' hp,norm_div,← mul_div_assoc]
    rw [mul_comm z p] at est
    exact div_le_div_of_nonneg_right (by linarith only [est]) np.le
  have aeq : (p/w-a)*z = p/w*(z-w)+(p-a*z) := by
    rw [mul_sub,div_mul_cancel₀ p nw,sub_mul]
    abel
  refine ⟨chord_est,?_⟩
  change ‖p/w-a‖ ≤ 5*ε
  rw [← mul_one ‖p/w-a‖,← hz,← norm_mul,aeq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_div,show ‖w‖ = 1 from hw,div_one,norm_sub_rev z w]
  have bound := (le_div_iff₀ np).mp chord_est
  rw [mul_comm ‖p‖]
  linarith

theorem observed_time (ht : τ ∈ Ioc l r) {w : ℂ} (hw : ‖w‖ = 1) {D : ℝ}
    (bound : (r-l)*‖w-node l r τ‖/4 ≤ D)
    (left : l + D < unroll l r w) (right : unroll l r w + D ≤ r) :
    |unroll l r w - τ| ≤ D := by
  have lr := ht.1.trans_le ht.2
  obtain ⟨u,_,eq,bd⟩ := circular_error (sub_pos.mpr lr) w (node l r τ) hw (node_unit _ _ _)
  rw [norm_sub_rev] at bd
  have hn : node l r τ = node l r (unroll l r w + u) := by
    refine eq.trans ?_
    conv => lhs; lhs; rw [← (unroll_spec lr w hw).2]
    unfold node
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have spec := unroll_bound lr (node_unit _ _ _) hn (bd.trans bound) left right
  rw [node_injective lr (unroll_spec lr _ (node_unit _ _ _)).1 ht
    (unroll_spec lr _ (node_unit _ _ _)).2,abs_sub_comm] at spec
  exact spec
#print axioms observed_ratio
#print axioms observed_time
end
end Sampling.Bins
end FromPosterior

section FromMeasured
open MeasureTheory Set
namespace Sampling.Mild
open Sampling.Bins
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : ℝ → X →L[ℂ] X} {g q : X →L[ℂ] ℂ} {l r τ : ℝ} {η : ℝ → X}

/-- Certify physical time whenever the observed error interval fits inside the bin.
The input state x and the vector jump d are arbitrary. The visible
amplitude is g d. κ covers error in forming the two weighted readings. -/
theorem measured_estimate (h : Sensor T g q) (x d : X) (ht : τ ∈ Ioc l r)
    (hi : IntervalIntegrable η volume l r)
    (Z F : ℝ → ℂ) (iZ : IntervalIntegrable Z volume l r) (iF : IntervalIntegrable F volume l r)
    (c : ℂ) {δ γ ρ κ σ ε : ℝ}
    (hz : ∀ v ∈ Icc l r, ‖Z v - g (path T l η x d τ v)‖ ≤ δ)
    (hf : ∀ v ∈ Ioc l r, ‖F v - q (path T l η x d τ v)‖ ≤ γ)
    (osc : ∀ v ∈ Ioc l r, ‖g (η v) - c‖ ≤ ρ)
    (m : ℕ → ℂ) (rounding : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ‖m k - sample l r k Z F‖ ≤ κ)
    (total : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → κ + cost l r k δ γ ≤ σ)
    (budget : σ + ρ*(r-l) ≤ ε) (nz : m 1 ≠ 0) :
    let w := nearest (m 2 / m 1)
    let t := unroll l r w
    let D := (r-l)*ε/‖m 1‖
    ‖m 1‖ - ε ≤ ‖g d‖ ∧ t ∈ Ioc l r ∧
      ‖m 1/w - g d‖ ≤ 5*ε ∧
      ‖w - node l r τ‖ ≤ 4*ε/‖m 1‖ ∧
      (l+D < t → t+D ≤ r → |t-τ| ≤ D) := by

  let y := path T l η x d τ
  have lr := ht.1.trans_le ht.2
  have ig := readings h x d τ lr.le hi g
  have iq := readings h x d τ lr.le hi q
  have ie : IntervalIntegrable (fun v => g (η v)) volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le lr.le] at hi ⊢
    exact g.integrable_comp hi
  obtain ⟨b,eq,db⟩ := drift h x d ht hi
  have err (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      ‖m k - sample l r k (state {()} (fun _ => τ) (fun _ => g d) b) (fun v => q (y v))‖ ≤ σ := by
    rw [← eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (sample l r k Z F) _).trans
      ((add_le_add (rounding k hk hk') (sample_error lr.le k ig iq iZ iF hz hf)).trans
        (total k hk hk'))
  have close (n : ℕ) (hn : n+1 ≤ 2) : ‖m (n+1) - g d * node l r τ ^ (n+1)‖ ≤ ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (err _ (by omega) hn)
      (one_moment_error ht (g d) b (fun v => q (y v)) (fun v => g (η v)) db iq ie c osc n)).trans budget)
  have h₁ : ‖m 1 - g d * node l r τ‖ ≤ ε := by simpa using close 0 (by decide)
  have h₂ : ‖m 2 - g d * node l r τ ^ 2‖ ≤ ε := close 1 (by decide)
  obtain ⟨phase,amp⟩ := observed_ratio (node_unit _ _ _) h₁ h₂ nz
  refine ⟨?_,(unroll_spec lr _ (nearest_unit _)).1,amp,phase,observed_time ht (nearest_unit _) ?_⟩
  · have lb := (norm_sub_norm_le (m 1) (g d * node l r τ)).trans h₁
    rw [norm_mul,node_unit,mul_one] at lb
    linarith
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left phase
    (sub_nonneg.mpr lr.le)) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by ring)
#print axioms measured_estimate
end
end Sampling.Mild
end FromMeasured

section FromNilLog
open NormedSpace Finset
namespace Sampling.Clocks
noncomputable section
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

def inc (a : D) (t : ℝ) : D := flow a t - 1
def logPart (n : ℕ) (d : D) := ∑ j ∈ range n, ((-1:ℝ)^j / (j+1:ℝ)) • d^(j+1)

theorem pow_deriv (a : D) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => inc a s ^ (n+1))
      ((n+1:ℝ) • (flow a t * (inc a t ^ n * a))) t := by
  letI : NormedAlgebra ℝ D := .restrictScalars ℝ ℂ D
  have h : HasDerivAt (inc a) (flow a t * a) t := (derivative a t).sub_const 1
  have cf : Commute (flow a t) a := ((Commute.refl a).smul_left (t:ℂ)).exp_left
  have cd : Commute (flow a t) (inc a t) :=
    (Commute.refl _).sub_right (Commute.one_right _)
  have ca : Commute a (inc a t) := cf.symm.sub_right (Commute.one_right _)
  have cp := cd.mul_left ca
  have val (i : ℕ) (hi : i ∈ range (n+1)) :
      inc a t ^ ((n+1).pred - i) * (flow a t * a) * inc a t ^ i =
        flow a t * (inc a t ^ n * a) := by
    have le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Nat.pred_succ,mul_assoc, (cp.pow_right i).eq,← mul_assoc,← pow_add,Nat.sub_add_cancel le,
      ← mul_assoc,← (cd.pow_right n).eq,mul_assoc]
  have hd := h.fun_pow' (n+1)
  rw [sum_congr rfl val,sum_const,card_range] at hd
  rw [← Nat.cast_succ,Nat.cast_smul_eq_nsmul]
  exact hd

theorem vanishing_products (a : D) (n m : ℕ) (hn : a^(n+m) = 0) (t : ℝ) :
    inc a t ^ n * a^m = 0 := by
  induction n generalizing m t with
  | zero => simpa using hn
  | succ n ih =>
    have hn' : a^(n+(m+1)) = 0 := by rw [show n+(m+1) = n+1+m by omega];exact hn
    have d (s : ℝ) : HasDerivAt (fun v => inc a v ^ (n+1) * a^m) 0 s := by
      have hd := (pow_deriv a n s).mul_const (a^m)
      rw [smul_mul_assoc,mul_assoc,mul_assoc,← pow_succ',ih (m+1) hn' s,mul_zero,smul_zero] at hd
      exact hd
    have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
    simpa only [inc,start,sub_self,zero_pow (Nat.succ_ne_zero n),zero_mul] using eq

theorem log_deriv (a : D) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun v => logPart n (inc a v)) (a - (-1:ℝ)^n • (inc a t ^ n * a)) t := by
  induction n with
  | zero => simp [logPart,hasDerivAt_const]
  | succ n ih =>
    have plus : flow a t * (inc a t ^ n * a) =
        inc a t ^ (n+1)*a + inc a t ^ n * a := by
      rw [← mul_assoc,show flow a t = inc a t + 1 by simp [inc],add_mul,one_mul,add_mul,pow_succ']
    have hd := ih.add ((pow_deriv a n t).const_smul ((-1:ℝ)^n/(n+1:ℝ)))
    rw [smul_smul,div_mul_cancel₀ _ (by positivity),plus,smul_add] at hd
    have e : (fun v => logPart (n+1) (inc a v)) =
        (fun v => logPart n (inc a v) + ((-1:ℝ)^n/(n+1:ℝ)) • inc a v ^ (n+1)) := by
      funext v
      rw [logPart,sum_range_succ,logPart]
    rw [e,pow_succ (a := (-1:ℝ)),mul_neg_one,neg_smul,sub_neg_eq_add]
    convert hd using 1
    abel

theorem finite_log (a : D) {n : ℕ} (hn : a^(n+1) = 0) (t : ℝ) :
    logPart n (inc a t) = t • a := by
  have d (s : ℝ) : HasDerivAt (fun v : ℝ => logPart n (inc a v) - v • a) 0 s := by
    have val := vanishing_products a n 1 hn s
    rw [pow_one] at val
    have hd := (log_deriv a n s).sub ((hasDerivAt_id' s).smul_const a)
    rw [val,smul_zero,sub_zero,one_smul,sub_self] at hd
    exact hd
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  apply sub_eq_zero.mp
  refine eq.trans ?_
  simp [logPart,inc,start]

#print axioms pow_deriv
#print axioms vanishing_products
#print axioms log_deriv
#print axioms finite_log
end
end Sampling.Clocks
end FromNilLog

section FromBlockLog
open NormedSpace Finset
namespace Sampling.Clocks
noncomputable section
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem factor_log (n : ℕ) (d : D) :
    ∃ b : D, Commute d b ∧ logPart n d = d*b := by
  letI : NormedAlgebra ℝ D := .restrictScalars ℝ ℂ D
  refine ⟨∑ j ∈ range n, ((-1:ℝ)^j/(j+1:ℝ)) • d^j,?_,?_⟩
  · apply Commute.sum_right
    intro j _
    exact ((Commute.refl d).pow_right j).smul_right _
  rw [logPart,mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm,pow_succ']

theorem same_order {a : D} {n : ℕ} (hn : a^(n+1) = 0)
    {t : ℝ} (ht : t ≠ 0) (k : ℕ) : inc a t ^ k = 0 ↔ a ^ k = 0 := by
  letI : NormedAlgebra ℝ D := .restrictScalars ℝ ℂ D
  constructor
  · intro zero
    obtain ⟨b,c,e⟩ := factor_log n (inc a t)
    have v := congrArg (fun z : D => z ^ k) ((finite_log a hn t).symm.trans e)
    change (t • a)^k = (inc a t * b)^k at v
    rw [smul_pow,c.mul_pow,zero,zero_mul] at v
    exact (smul_eq_zero.mp v).resolve_left (pow_ne_zero _ ht)
  intro h
  simpa using vanishing_products a k 0 (by simpa using h) t

theorem normalize_flow (a : D) (z : ℂ) (t : ℝ) :
    flow z (-t) • flow (algebraMap ℂ D z + a) t = flow a t := by
  letI : NormedAlgebra ℚ D := .restrictScalars ℚ ℂ D
  have comm : Commute ((t:ℂ) • algebraMap ℂ D z) ((t:ℂ) • a) :=
    ((show Commute (algebraMap ℂ D z) a from Algebra.commutes z a).smul_left _).smul_right _
  have map : flow (algebraMap ℂ D z) t = algebraMap ℂ D (flow z t) := by
    unfold flow
    rw [NormedSpace.map_exp (algebraMap ℂ D) (continuous_algebraMap ℂ D),smul_eq_mul,
      map_mul,Algebra.smul_def]
  have e : flow (algebraMap ℂ D z + a) t = flow (algebraMap ℂ D z) t * flow a t := by
    unfold flow
    rw [smul_add,exp_add_of_commute comm]
  rw [e,map,← Algebra.smul_def,smul_smul,← law,neg_add_cancel,start,one_smul]

/-- On a primary summand, the sampled operator and the selected scalar
logarithm recover the generator and the entire test for nilpotent order. -/
theorem recover_block (G : D) (z : ℂ) {n : ℕ} (hn : (G - algebraMap ℂ D z)^(n+1) = 0)
    {t : ℝ} (ht : t ≠ 0) :
    let d := flow z (-t) • flow G t - 1
    algebraMap ℂ D z + t⁻¹ • logPart n d = G ∧
      ∀ k : ℕ, d^k = 0 ↔ (G - algebraMap ℂ D z)^k = 0 := by
  let a := G - algebraMap ℂ D z
  have e : flow z (-t) • flow G t - 1 = inc a t := by
    have h := normalize_flow a z t
    rw [show algebraMap ℂ D z + a = G by unfold a; abel] at h
    rw [h,inc]
  dsimp only
  rw [e,finite_log a hn t,inv_smul_smul₀ ht]
  exact ⟨by unfold a; abel, same_order hn ht⟩
#print axioms factor_log
#print axioms same_order
#print axioms normalize_flow
#print axioms recover_block
end
end Sampling.Clocks
end FromBlockLog

section FromColumns
open NormedSpace Finset
namespace Sampling.Clocks
noncomputable section
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

/-- Right factors represent arbitrary simultaneous test columns. -/
theorem vanishing_columns (a x : D) (n : ℕ) (hn : a^n*x = 0) (t : ℝ) :
    inc a t ^ n * x = 0 := by
  induction n generalizing x t with
  | zero => simpa using hn
  | succ n ih =>
    have hn' : a^n * (a*x) = 0 := by rw [← mul_assoc,← pow_succ];exact hn
    have d (s : ℝ) : HasDerivAt (fun v => inc a v ^ (n+1) * x) 0 s := by
      have hd := (pow_deriv a n s).mul_const x
      rw [smul_mul_assoc,mul_assoc,mul_assoc,ih (a*x) hn' s,mul_zero,smul_zero] at hd
      exact hd
    have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
    simpa only [inc,start,sub_self,zero_pow (Nat.succ_ne_zero n),zero_mul] using eq

theorem finite_log_on (a x : D) {n : ℕ} (hn : a^(n+1)*x = 0) (t : ℝ) :
    logPart n (inc a t)*x = t • (a*x) := by
  have d (s : ℝ) : HasDerivAt (fun v : ℝ => logPart n (inc a v)*x - v • (a*x)) 0 s := by
    have val := vanishing_columns a (a*x) n (by rw [← mul_assoc,← pow_succ];exact hn) s
    have hd := ((log_deriv a n s).mul_const x).sub ((hasDerivAt_id' s).smul_const (a*x))
    rw [sub_mul,smul_mul_assoc,mul_assoc,val,smul_zero,sub_zero,one_smul,sub_self] at hd
    exact hd
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  apply sub_eq_zero.mp
  refine eq.trans ?_
  simp [logPart,inc,start]

theorem column_order {a x : D} {n : ℕ} (hn : a^(n+1)*x = 0)
    {t : ℝ} (ht : t ≠ 0) (k : ℕ) : inc a t ^ k * x = 0 ↔ a ^ k * x = 0 := by
  refine ⟨?_,fun hx => vanishing_columns a x k hx t⟩
  let d := inc a t
  have pow (j : ℕ) : logPart n d ^ j * x = t^j • (a^j*x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have van : a^(n+1)*(a^j*x) = 0 := by
        rw [← mul_assoc, (Commute.refl a |>.pow_left (n+1) |>.pow_right j).eq,
          mul_assoc,hn,mul_zero]
      rw [pow_succ',mul_assoc,ih,mul_smul_comm,show logPart n d * (a^j*x) =
        t • (a*(a^j*x)) from finite_log_on a _ van t,smul_smul,pow_succ t,pow_succ' a,mul_assoc]
  intro hx
  obtain ⟨b,c,e⟩ := factor_log n d
  have v := pow k
  rw [e,c.eq,c.symm.mul_pow,mul_assoc,show d^k*x = 0 from hx,mul_zero] at v
  exact (smul_eq_zero.mp v.symm).resolve_left (pow_ne_zero _ ht)

/-- A column fixed by the two shifts is annihilated by the generator. -/
theorem fixed_column {a x : D} {h k : ℝ} (irr : Irrational (h/k))
    (hu : inc a h * x = 0) (hv : inc a k * x = 0) : a*x = 0 := by
  have eq (s : ℝ) (h : inc a s*x = 0) : flow a s*x = x := by
    rwa [inc,sub_mul,one_mul,sub_eq_zero] at h
  let S : AddSubgroup ℝ := {
    carrier := {s | flow a s*x = x}
    zero_mem' := by change flow a 0*x = x; rw [start,one_mul]
    add_mem' := by
      intro u v hu hv
      change flow a u*x = x at hu
      change flow a v*x = x at hv
      change flow a (u+v)*x = x
      rw [law,mul_assoc,hv,hu]
    neg_mem' := by
      intro t ht
      change flow a t*x = x at ht
      change flow a (-t)*x = x
      calc
        _ = flow a (-t)*(flow a t*x) := by rw [ht]
        _ = x := by rw [← mul_assoc,← law,neg_add_cancel,start,one_mul]
  }
  have sub : ({h,k} : Set ℝ) ⊆ S := by
    intro s hs
    rcases Set.mem_insert_iff.mp hs with e|e
    · subst s; exact eq _ hu
    rw [show s = k from e]
    exact eq _ hv
  have den : Dense (S : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr irr).mono ((AddSubgroup.closure_le S).mpr sub)
  have ct : Continuous (fun t => flow a t*x) :=
    continuous_iff_continuousAt.mpr fun t => ((derivative a t).mul_const x).continuousAt
  have e : (fun t => flow a t*x) = fun _ => x :=
    Continuous.ext_on den ct continuous_const (fun _ hs => hs)
  have d := (derivative a 0).mul_const x
  rw [start,one_mul,e] at d
  exact d.unique (hasDerivAt_const _ _)

#print axioms vanishing_columns
#print axioms finite_log_on
#print axioms column_order
#print axioms fixed_column
end
end Sampling.Clocks
end FromColumns

section FromJoint
open NormedSpace
namespace Sampling.Clocks
noncomputable section
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem with_generator (a : D) (t : ℝ) : Commute (inc a t) a :=
  (((Commute.refl a).smul_left (t:ℂ)).exp_left).sub_left (Commute.one_left _)

theorem joint_vanish {a x : D} {h k : ℝ} (irr : Irrational (h/k))
    (m n : ℕ) (hu : inc a h ^ m * x = 0) (hv : inc a k ^ n * x = 0) :
    a^(m+n)*x = 0 := by
  have comm : Commute (inc a h) (inc a k) := by
    have flowc : Commute (flow a h) (flow a k) := by
      change flow a h * flow a k = flow a k * flow a h
      rw [← law,← law,add_comm h]
    exact (flowc.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  induction m generalizing n x with
  | zero =>
    rw [pow_zero,one_mul] at hu
    rw [hu,mul_zero]
  | succ m im =>
    induction n generalizing x with
    | zero =>
      rw [pow_zero,one_mul] at hv
      rw [hv,mul_zero]
    | succ n jn =>
      have u' : inc a h ^ m * (inc a h*x) = 0 := by rw [← mul_assoc,← pow_succ,hu]
      have v' : inc a k ^ (n+1) * (inc a h*x) = 0 := by
        rw [← mul_assoc,← (comm.pow_right _).eq,mul_assoc,hv,mul_zero]
      have u'' : inc a h ^ (m+1) * (inc a k*x) = 0 := by
        rw [← mul_assoc,(comm.pow_left _).eq,mul_assoc,hu,mul_zero]
      have v'' : inc a k ^ n * (inc a k*x) = 0 := by rw [← mul_assoc,← pow_succ,hv]
      have uh := im (x := inc a h*x) (n+1) u' v'
      have vk := jn (x := inc a k*x) u'' v''
      rw [show m+1+(n+1) = (m+(n+1))+1 by omega,pow_succ',mul_assoc]
      apply fixed_column irr
      · rw [← mul_assoc,((with_generator a h).pow_right _).eq,mul_assoc,uh]
      rw [← mul_assoc,((with_generator a k).pow_right _).eq,mul_assoc,
        show m+(n+1) = m+1+n by omega,vk]

theorem joint_kernels {a x : D} {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    (m : ℕ) : inc a h ^ m * x = 0 ∧ inc a k ^ m * x = 0 ↔ a^m*x = 0 := by
  constructor
  · rintro ⟨hu,hv⟩
    have hvn : a^(m+m+1)*x = 0 := by
      rw [pow_succ',mul_assoc,joint_vanish irr m m hu hv,mul_zero]
    exact (column_order hvn hh m).mp hu
  exact fun e => ⟨vanishing_columns a x m e h,vanishing_columns a x m e k⟩

def normalized (z : ℂ) (s : ℝ) (U : D) := flow z (-s) • U - 1

/-- Direct reconstruction from the sampled shifts at two incommensurate times.
The equivalence holds at every order, including for a singular primary component. -/
theorem primary_recovery (G x : D) (z : ℂ) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    (n : ℕ) :
    let u := normalized z h (flow G h)
    let v := normalized z k (flow G k)
    (u^(n+1)*x = 0 ∧ v^(n+1)*x = 0 ↔ (G-algebraMap ℂ D z)^(n+1)*x = 0) ∧
    (u^(n+1)*x = 0 → v^(n+1)*x = 0 →
      G*x = z • x + h⁻¹ • (logPart n u * x)) := by
  let a := G-algebraMap ℂ D z
  have e (t : ℝ) : normalized z t (flow G t) = inc a t := by
    have eq := normalize_flow a z t
    rw [show algebraMap ℂ D z + a = G by unfold a; abel] at eq
    rw [normalized,eq,inc]
  dsimp only
  rw [e,e]
  have eqv := joint_kernels (a := a) (x := x) irr hh (n+1)
  refine ⟨eqv,?_⟩
  intro u v
  rw [finite_log_on a x (eqv.mp ⟨u,v⟩) h,inv_smul_smul₀ hh]
  unfold a
  rw [sub_mul,Algebra.smul_def]
  abel
#print axioms with_generator
#print axioms joint_vanish
#print axioms joint_kernels
#print axioms primary_recovery
end
end Sampling.Clocks
end FromJoint
