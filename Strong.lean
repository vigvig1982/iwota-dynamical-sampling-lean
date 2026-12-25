import Lifting
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

open Set Filter Topology MeasureTheory
open Sampling.Volterra
namespace Sampling.Strong
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Uniform boundedness and joint continuity are consequences of
strong continuity on the observed block. -/
theorem extend (T : ℝ → X →L[ℝ] X) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ x, ContinuousOn (fun t => T t x) (Icc 0 b)) :
    ∃ G : Family X, ∀ t ∈ Icc 0 b, G.T t = T t := by
  let c := fun t : ℝ => min b (max 0 t)
  have inside (t : ℝ) : c t ∈ Icc 0 b :=
    ⟨le_min hb (le_max_left _ _), min_le_left _ _⟩
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  let S := fun t => T (c t)
  have orb (x : X) : Continuous (fun t => S t x) := (ht x).comp_continuous hc inside
  have pt (x : X) : ∃ M : ℝ, ∀ t, ‖S t x‖ ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn (ht x).norm).bddAbove
    exact ⟨M, fun t => hM ⟨c t,inside t,rfl⟩⟩
  obtain ⟨M,hM⟩ := banach_steinhaus (g:=S) pt
  have hn := (norm_nonneg _).trans (hM 0)
  have joint : Continuous (fun p : ℝ × X => S p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have a : Tendsto (fun q : ℝ × X => M * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using ((continuous_const.mul (continuous_snd.sub continuous_const).norm :
        Continuous (fun q : ℝ × X => M*‖q.2-p.2‖)).tendsto p)
    have c' : Tendsto (fun q : ℝ × X => ‖S q.1 p.2 - S p.1 p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using ((((orb p.2).comp continuous_fst).sub continuous_const).norm :
        Continuous (fun q : ℝ × X => ‖S q.1 p.2-S p.1 p.2‖)).tendsto p
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have high : Tendsto (fun q : ℝ × X => M * ‖q.2-p.2‖ + ‖S q.1 p.2-S p.1 p.2‖)
        (𝓝 p) (𝓝 0) := by simpa using a.add c'
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ high
    intro q
    apply (norm_sub_le_norm_sub_add_norm_sub _ (S q.1 p.2) _).trans
    rw [← map_sub]
    exact add_le_add (((S q.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) le_rfl
  refine ⟨⟨S,joint,M,hn,hM⟩,fun t h => ?_⟩
  change T (min b (max 0 t)) = _
  rw [max_eq_right h.1,min_eq_right h.2]

omit [CompleteSpace X] in
theorem integral_agrees {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ℝ → X →L[ℝ] X) (B : W →L[ℝ] X) (G : Family X) {b t : ℝ}
    (eq : ∀ v ∈ Icc 0 b, G.T v = T v) (ht : t ∈ Icc 0 b) (u : ℝ → W) :
    (∫ s in (0:ℝ)..t, G.T (t-s) (B (u s))) = ∫ s in (0:ℝ)..t, T (t-s) (B (u s)) := by
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [eq _ ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩]

theorem continuous_iff {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : ℝ → X →L[ℝ] X) (B : W →L[ℝ] X) (C : X →L[ℝ] Y)
    {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K) (hs : ‖T b‖ < 1)
    (ht : ∀ x, ContinuousOn (fun t => T t x) (Icc 0 b)) :
    let μ := volume.restrict (Ioc (0:ℝ) b)
    let E := fun u : Lp W 2 μ => ∫ s in (0:ℝ)..b, T (b-s) (B (u s))
    ∃ O : X → Lp W 2 μ → Lp Y 2 μ,
      (∀ x u, ∀ᵐ t ∂μ, O x u t =
        C (T t x + ∫ s in (0:ℝ)..t, T (t-s) (B (u s)))) ∧
      ((∃ R : Lp Y 2 μ →L[ℝ] Lp W 2 μ, ‖R‖ ≤ K ∧
        ∀ (x : ℕ → X) (u : ℕ → Lp W 2 μ) (p : Lp W 2 μ),
        (∀ j, x (j+1) = T b (x j)+E (u j)) →
        Tendsto u atTop (𝓝 p) → ∃ y, Tendsto (fun j => O (x j) (u j)) atTop (𝓝 y) ∧ R y = p) ↔
      ∀ x p, x = T b x + E p → ‖p‖ ≤ K*‖O x p‖) := by
  obtain ⟨G,eq⟩ := extend T hb.le ht
  have mem : b ∈ Icc (0:ℝ) b := ⟨hb.le,le_rfl⟩
  obtain ⟨O,formula,iff⟩ := Lifting.lift_iff G B C hb hk (by rwa [eq _ mem])
  refine ⟨O,?_,?_⟩
  · intro x u
    filter_upwards [formula x u,ae_restrict_mem (μ:=volume)
      (show MeasurableSet (Ioc (0:ℝ) b) from measurableSet_Ioc)] with t he ht'
    have mt : t ∈ Icc 0 b := ⟨ht'.1.le,ht'.2⟩
    rw [he,eq _ mt,integral_agrees T B G eq mt]
  simp only [eq _ mem,integral_agrees T B G eq mem] at iff
  exact iff

#print axioms extend
#print axioms integral_agrees
#print axioms continuous_iff
end
end Sampling.Strong
