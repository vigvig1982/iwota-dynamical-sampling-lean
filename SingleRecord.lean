import PeriodicSource
open Set MeasureTheory
namespace Sampling.SingleRecord
noncomputable section

/-! Theorem 4.10. The decoder only receives the restriction to the
closed interval. The source has a Lipschitz bound on that interval alone. -/

def Fits (h K b : ℝ) (u : ℝ → ℝ) (y : Icc (-h) h → ℝ) : Prop :=
  (∀ s ∈ Icc (-h) h, ∀ t ∈ Icc (-h) h, |u s-u t| ≤ K*|s-t|) ∧
  ∀ t : Icc (-h) h, |y t - (b + ∫ s in (0:ℝ)..t.val, u s)| ≤ K*h^2/2

theorem endpoint_error {h K b : ℝ} (hh : 0 < h) (hk : 0 ≤ K)
    (u : ℝ → ℝ) (y : Icc (-h) h → ℝ) (fit : Fits h K b u y) :
    |(y ⟨h,by constructor <;> linarith⟩ - y ⟨-h,by constructor <;> linarith⟩)/(2*h) - u 0| ≤ K*h := by
  have lip : LipschitzOnWith ⟨K,hk⟩ u (Icc (-h) h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [Real.dist_eq] using fit.1 s hs t ht
  have hi := lip.continuousOn.intervalIntegrable_of_Icc (show -h ≤ h by linarith) (μ := volume)
  have bound : |∫ t in -h..h, (u t - u 0)| ≤ K*h^2 := by
    have mono : ‖∫ t in -h..h, (u t - u 0)‖ ≤ ∫ t in -h..h, K*|t| := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith : -h ≤ h) _
        ((continuous_const.mul continuous_id.abs).intervalIntegrable _ _)
      apply Filter.Eventually.of_forall
      intro t ht
      simpa only [Real.norm_eq_abs,sub_zero] using
        fit.1 t ⟨ht.1.le,ht.2⟩ 0 ⟨by linarith,hh.le⟩
    have right : (∫ t in (0:ℝ)..h, |t|) = h^2/2 := by
      have e : (∫ t in (0:ℝ)..h, |t|) = ∫ t in (0:ℝ)..h, t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hh.le]
        exact fun t ht => abs_of_nonneg ht.1
      rw [e,integral_id]
      ring
    have left : (∫ t in -h..(0:ℝ), |t|) = h^2/2 := by
      have e : (∫ t in -h..(0:ℝ), |t|) = ∫ t in -h..(0:ℝ), -t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by linarith : -h ≤ 0)]
        exact fun t ht => abs_of_nonpos ht.2
      rw [e,intervalIntegral.integral_neg,integral_id]
      ring
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (f := fun t : ℝ => |t|)
        (continuous_id.abs.intervalIntegrable _ _ : IntervalIntegrable (fun t : ℝ => |t|) volume (-h) 0)
        (continuous_id.abs.intervalIntegrable _ _ : IntervalIntegrable (fun t : ℝ => |t|) volume 0 h),
      left,right] at mono
    linarith
  have l := abs_le.mp (fit.2 ⟨-h,by constructor <;> linarith⟩)
  have r := abs_le.mp (fit.2 ⟨h,by constructor <;> linarith⟩)
  have i₁ : IntervalIntegrable u volume (-h) 0 :=
    hi.mono_set (by rw [uIcc_of_le (by linarith : -h ≤ 0),uIcc_of_le (by linarith : -h ≤ h)]
                    exact Icc_subset_Icc le_rfl hh.le)
  have i₂ : IntervalIntegrable u volume 0 h :=
    hi.mono_set (by rw [uIcc_of_le hh.le,uIcc_of_le (by linarith : -h ≤ h)]
                    exact Icc_subset_Icc (by linarith) le_rfl)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    intervalIntegral.integral_symm 0 (-h),abs_le] at bound
  dsimp only at l r
  have hpos : 0 < 2*h := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hpos]
    linarith
#print axioms endpoint_error

theorem minimax {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (R : ℝ) :
    (∃ F : (Icc (-h) h → ℝ) → ℝ, ∀ (y : Icc (-h) h → ℝ) (u : ℝ → ℝ) (b : ℝ),
      Fits h K b u y → |F y - u 0| ≤ R) ↔ K*h ≤ R := by
  constructor
  · rintro ⟨F,hF⟩
    apply (PeriodicSource.periodic_minimax hh hk R).mp
    refine ⟨fun y => F (fun t => y t.val),?_⟩
    intro y u b fit
    exact hF _ u b ⟨fun s _ t _ => fit.2.2.1 s t, fun t => fit.2.2.2 t.val⟩
  · intro bound
    refine ⟨fun y => (y ⟨h,by constructor <;> linarith⟩ -
      y ⟨-h,by constructor <;> linarith⟩)/(2*h), ?_⟩
    exact fun y u b fit => (endpoint_error hh hk u y fit).trans bound
#print axioms minimax

theorem radius {h K σ : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (he : σ = K*h^2/2) :
    Real.sqrt (2*K*σ) = K*h := by
  rw [he,show 2*K*(K*h^2/2) = (K*h)^2 by ring,Real.sqrt_sq (by positivity)]
#print axioms radius
end
end Sampling.SingleRecord
