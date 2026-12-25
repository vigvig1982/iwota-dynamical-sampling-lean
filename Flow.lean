import Bands
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Topology MeasureTheory Sampling.Convolver
open scoped BoundedContinuousFunction
namespace Sampling.HalfLine
noncomputable section

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure Flow (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  T : ℝ → X →L[ℂ] X
  start : T 0 = 1
  law : ∀ h s, 0 ≤ h → 0 ≤ s → T (h+s) = T h * T s
  orbit : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
  M : ℝ
  pos : 0 ≤ M
  r : ℝ
  neg : r < 0
  bound : ∀ s, 0 ≤ s → ‖T s‖ ≤ M * Real.exp (r*s)

variable (F : Flow X)
def wt (s : ℝ) := F.M * Real.exp (F.r*s)
def posTime (s : ℝ) := F.T (max s 0)
def run (p : ℝ →ᵇ X) (t : ℝ) := ∫ s in Ioi (0:ℝ), F.T s (p (t-s))

omit [CompleteSpace X] in
theorem strong (x : X) : Continuous (fun s => posTime F s x) :=
  (F.orbit x).comp_continuous (continuous_id.max continuous_const) fun t => (show 0 ≤ max t 0 from le_max_right _ _)

omit [CompleteSpace X] in
theorem majorant : IntegrableOn (wt F) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi F.neg 0).const_mul F.M

omit [CompleteSpace X] in
theorem decay : Tendsto (wt F) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => F.r * s) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg F.neg).mpr tendsto_id
  simpa [wt,Function.comp_def] using (Real.tendsto_exp_atBot.comp ht).const_mul F.M

omit [CompleteSpace X] in
theorem joint (p : ℝ → X) (cp : Continuous p) :
    Continuous (fun s => posTime F s (p s)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have b : ∀ s, ‖posTime F s‖ ≤ F.M := by
    intro s
    refine (F.bound _ (le_max_right s 0)).trans ?_
    exact mul_le_of_le_one_right F.pos (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg F.neg.le (le_max_right _ _)))
  have h := ((cp.sub (continuous_const (y:=p a))).norm.tendsto a).const_mul F.M
  have l := (((strong F (p a)).sub (continuous_const (y:=posTime F a (p a)))).norm.tendsto a)
  have lim : Tendsto (fun s => F.M*‖p s-p a‖ + ‖posTime F s (p a)-posTime F a (p a)‖)
      (𝓝 a) (𝓝 0) := by simpa using h.add l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ lim
  intro s
  refine (norm_sub_le_norm_sub_add_norm_sub _ (posTime F s (p a)) _).trans ?_
  rw [← map_sub]
  exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (b s) (norm_nonneg _))) le_rfl

omit [CompleteSpace X] in
theorem dominated (p : ℝ →ᵇ X) (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ‖F.T s (p (t-s))‖ ≤ wt F s * ‖p‖ := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  exact ((F.T s).le_opNorm _).trans (mul_le_mul (F.bound s (le_of_lt hs))
    (p.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (F.bound s (le_of_lt hs))))

omit [CompleteSpace X] in
theorem integrable (p : ℝ →ᵇ X) (t : ℝ) :
    IntegrableOn (fun s => F.T s (p (t-s))) (Ioi (0:ℝ)) := by
  refine ((majorant F).mul_const ‖p‖).mono' ?_ (dominated F p t)
  refine (joint F (fun s => p (t-s)) (p.continuous.comp ((continuous_const (y:=t)).sub continuous_id))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  simp only [posTime,max_eq_left (show 0 ≤ s from le_of_lt hs)]

omit [CompleteSpace X] in
theorem operator :
    ∃ R : (ℝ →ᵇ X) →L[ℂ] (ℝ →ᵇ X), ∀ p t, R p t = run F p t := by
  let d := ∫ s in Ioi (0:ℝ), wt F s
  have hn : 0 ≤ d := integral_nonneg fun s => mul_nonneg F.pos (Real.exp_pos _).le
  have c (p : ℝ →ᵇ X) : Continuous (run F p) := by
    apply continuous_of_dominated (fun t => (integrable F p t).aestronglyMeasurable)
      (dominated F p) ((majorant F).mul_const ‖p‖)
    exact Eventually.of_forall fun s => (F.T s).continuous.comp
      (p.continuous.comp (continuous_id.sub continuous_const))
  have b (p : ℝ →ᵇ X) (t : ℝ) : ‖run F p t‖ ≤ d*‖p‖ := by
    unfold d
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((majorant F).mul_const ‖p‖) (dominated F p t)
  let L : (ℝ →ᵇ X) →ₗ[ℂ] (ℝ →ᵇ X) := {
    toFun p := BoundedContinuousFunction.ofNormedAddCommGroup (run F p) (c p) _ (b p)
    map_add' := by
      intro p q
      ext1 t
      change run F (p+q) t = run F p t + run F q t
      simp only [run,BoundedContinuousFunction.add_apply,map_add,
        integral_add (integrable F p t) (integrable F q t)]
    map_smul' := by
      intro a p
      ext1 t
      change run F (a • p) t = a • run F p t
      simp only [run,BoundedContinuousFunction.smul_apply,map_smul,integral_smul] }
  have bd (p) : ‖L p‖ ≤ d*‖p‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hn (norm_nonneg _))).mpr (b p)
  exact ⟨L.mkContinuous _ bd,fun _ _ => rfl⟩

#print axioms strong
#print axioms majorant
#print axioms decay
#print axioms joint
#print axioms dominated
#print axioms integrable
#print axioms operator
end
end Sampling.HalfLine


open Set Filter Topology MeasureTheory Sampling.HalfLine
open scoped BoundedContinuousFunction
namespace Sampling.Split
noncomputable section

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F : Flow X)

omit [CompleteSpace X] in
theorem shift (g : ℝ → X) (h : ℝ) :
    (∫ s in Ioi h, g s) = ∫ s in Ioi (0:ℝ), g (s+h) := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi h).indicator g) h]
  apply integral_congr_ae
  filter_upwards with s
  simp [indicator,mem_Ioi]

/-- Split the bounded response at zero. The older history becomes an
ordinary initial state. This uses strong continuity only. -/
theorem split (p : ℝ →ᵇ X) {t : ℝ} (ht : 0 ≤ t) :
    run F p t = (∫ s in (0:ℝ)..t, F.T s (p (t-s))) + F.T t (run F p 0) := by
  have h := HalfLine.integrable F p t
  have b := h.mono_set (Ioi_subset_Ioi ht)
  unfold run
  rw [← intervalIntegral.integral_interval_add_Ioi h b,shift,
    ← (F.T t).integral_comp_comm (HalfLine.integrable F p 0)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  rw [show t-(s+t) = 0-s by ring,add_comm s t,F.law _ _ ht (show 0 ≤ s from le_of_lt hs)]
  rfl

omit [CompleteSpace X] in
theorem vanishing {p : ℝ →ᵇ X} (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (run F p) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun t s : ℝ => F.T s (p (t-s))) (f:=fun _ => (0:X)) (fun s => wt F s * ‖p‖)
    (Eventually.of_forall fun t => (HalfLine.integrable F p t).aestronglyMeasurable)
    (Eventually.of_forall (dominated F p)) ((majorant F).mul_const ‖p‖)
  have a (s : ℝ) : Tendsto (fun t => F.T s (p (t-s))) atTop (𝓝 0) := by
    have hs : Tendsto (fun t => t-s) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    simpa [Function.comp_def] using ((F.T s).continuous.tendsto _).comp (hp.comp hs)
  simpa [run] using h (Eventually.of_forall a)

omit [CompleteSpace X] in
theorem initial (x : X) : Tendsto (fun t => F.T t x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t => wt F t * ‖x‖) atTop (𝓝 0) by
      simpa using (decay F).mul_const ‖x‖)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact ((F.T t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (F.bound t ht) (norm_nonneg _))

omit [CompleteSpace X] in
theorem act (B : W →L[ℂ] X) :
    ∃ L : (ℝ →ᵇ W) →L[ℂ] (ℝ →ᵇ X), ∀ p t, L p t = B (p t) := by
  have b (p : ℝ →ᵇ W) (t : ℝ) : ‖B (p t)‖ ≤ ‖B‖ * ‖p‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm _) (norm_nonneg _))
  let L : (ℝ →ᵇ W) →ₗ[ℂ] (ℝ →ᵇ X) := {
    toFun p := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => B (p t)) (B.continuous.comp p.continuous) _ (b p)
    map_add' := by
      intro p q
      ext1 t
      exact B.map_add (p t) (q t)
    map_smul' := by
      intro a p
      ext1 t
      exact B.map_smul a (p t) }
  have bd (p) : ‖L p‖ ≤ ‖B‖*‖p‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (b p)
  exact ⟨L.mkContinuous _ bd,fun _ _ => rfl⟩

#print axioms shift
#print axioms split
#print axioms vanishing
#print axioms initial
#print axioms act
end
end Sampling.Split

