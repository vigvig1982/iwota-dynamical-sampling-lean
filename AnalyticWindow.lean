import Progress

/-! Theorem 2.1. The initial integral upper bound supplies integrability
at zero. Analyticity handles every compact interval of positive times.
No instantaneous Bessel bound or continuity at zero is needed. -/
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace Sampling.Window
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Countable I]

/-- Adjoint followed by restriction of scalars is real-linear and continuous. -/
def adjointReal : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) :=
  (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).comp
    ({ toFun := fun A => ContinuousLinearMap.adjoint A
       map_add' := fun x y => map_add _ x y
       map_smul' := by
         intro r A
         change ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A
         rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
       cont := ContinuousLinearMap.adjoint.continuous } :
        (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H))

omit [InnerProductSpace ℂ H] [CompleteSpace H] [Countable I] in
theorem integrable (f : I → ℝ → H → ℝ)
    (pos : ∀ i t x, 0 ≤ f i t x) (ct : ∀ i x, ContinuousOn (fun t => f i t x) (Ioi 0))
    {T : ℝ} (ht : 0 < T) (init : IntegralFrame f T) (i : I) (x : H)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f i t x) volume a b := by
  obtain ⟨_,B,_,_,bound⟩ := init
  have hT : IntervalIntegrable (fun t => f i t x) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    refine ⟨((ct i x).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun t => pos i t x))).mpr
    refine lt_of_le_of_lt ?_ ((bound x).2.trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_mono (fun t => ENNReal.le_tsum (f := fun j => ENNReal.ofReal (f j t x)) i)
  have hb := ha.trans hab
  have toB : IntervalIntegrable (fun t => f i t x) volume 0 b := by
    rcases le_total b T with h|h
    · apply hT.mono_set
      rw [uIcc_of_le hb, uIcc_of_le ht.le]
      exact Icc_subset_Icc le_rfl h
    · exact hT.trans (ContinuousOn.intervalIntegrable_of_Icc h
        ((ct i x).mono fun _ hy => ht.trans_le hy.1))
  apply toB.mono_set
  rw [uIcc_of_le hab,uIcc_of_le hb]
  exact Icc_subset_Icc ha le_rfl
#print axioms integrable

theorem transfer (U : ℝ → H →L[ℂ] H)
    (law : ∀ s ≥ 0, ∀ t ≥ 0, U (s+t) = (U s).comp (U t))
    (analytic : AnalyticOnNhd ℝ U (Ioi 0)) (g : I → H)
    {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,U t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hl : 0 < L) :
    IntegralFrame (fun i t x => ‖⟪x,U t (g i)⟫_ℂ‖^2) L := by
  let W := fun t => adjointReal (U t)
  let C := fun i => (innerSL ℂ (g i)).restrictScalars ℝ
  have sem : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, W (s+t) x = W t (W s x) := by
    intro s hs t ht' x
    change ContinuousLinearMap.adjoint (U (s+t)) x = _
    rw [law s hs t ht',ContinuousLinearMap.adjoint_comp]
    rfl
  have an : AnalyticOnNhd ℝ W (Ioi 0) :=
    fun t ht' => ((adjointReal (H := H)).analyticAt (U t)).comp (analytic t ht')
  have sc (i : I) (t : ℝ) (x : H) : ‖⟪x,U t (g i)⟫_ℂ‖ = ‖C i (W t x)‖ := by
    change _ = ‖⟪g i, ContinuousLinearMap.adjoint (U t) x⟫_ℂ‖
    rw [ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  simp_rw [sc] at frame ⊢
  let f := fun i t x => ‖C i (W t x)‖^2
  have pos : ∀ i t x, 0 ≤ f i t x := fun _ _ _ => sq_nonneg _
  have ct (i : I) (x : H) : ContinuousOn (fun t => f i t x) (Ioi 0) := by
    intro t tp
    have w := (an t tp).continuousAt
    exact (((C i).continuous.continuousAt.comp (w.clm_apply continuousAt_const)).norm.pow 2).continuousWithinAt
  have hi := integrable f pos ct ht frame
  apply (integral_frame_iff hl f pos (fun i x => hi i x 0 L le_rfl hl.le)).mpr
  exact sum_sensor_window W C sem an hi ht
    ((integral_frame_iff ht f pos (fun i x => hi i x 0 T le_rfl ht.le)).mp frame) L hl
#print axioms transfer
end
end Sampling.Window
