import Progress
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped Topology Manifold ContDiff
namespace Sampling.Smooth
noncomputable section

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (H : ℝ → W →L[ℂ] Y)

/- Correct a single frequency inverse by inverting a nearby endomorphism. -/
omit [CompleteSpace Y] in
theorem neighborhood {x : ℝ} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (D : Y →L[ℂ] W) (hd : ∀ w, D (H x w) = w) :
    ∃ U ∈ 𝓝 x, ∃ f : ℝ → Y →L[ℂ] W, ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ U, ∀ w, f y (H y w) = w := by
  let A := (ContinuousLinearMap.compL ℂ W Y W D).restrictScalars ℝ
  let B := ((ContinuousLinearMap.compL ℂ Y W W).flip D).restrictScalars ℝ
  let M := fun t => A (H t)
  have diff (y) (hy : ContDiffAt ℝ ∞ H y) : ContDiffAt ℝ ∞ M y :=
    A.contDiff.contDiffAt.comp y hy
  have one : M x = 1 := ContinuousLinearMap.ext hd
  have hu : IsUnit (M x) := one.symm ▸ isUnit_one
  have near : ∀ᶠ t in 𝓝 x, IsUnit (M t) :=
    (diff x h.self_of_nhds).continuousAt.eventually (Units.isOpen.eventually_mem hu)
  let U := {t | ContDiffAt ℝ ∞ H t ∧ IsUnit (M t)}
  refine ⟨U,h.and near,fun t => B (Ring.inverse (M t)),?_,?_⟩
  · intro t ht
    have inv : ContDiffAt ℝ ∞ Ring.inverse (M t) := contDiffAt_ringInverse ℝ ht.2.unit
    exact (B.contDiff.contDiffAt.comp t (inv.comp t (diff t ht.1))).contDiffWithinAt
  intro t ht w
  change (Ring.inverse (M t) * M t) w = w
  rw [Ring.inverse_mul_cancel (M t) ht.2,ContinuousLinearMap.one_apply]

def acceptable (K O : Set ℝ) (x : ℝ) : Set (Y →L[ℂ] W) :=
  {D | (x ∈ K → ∀ w, D (H x w) = w) ∧ (x ∉ O → D = 0)}

omit [CompleteSpace W] [CompleteSpace Y] in
theorem convex (K O : Set ℝ) (x : ℝ) : Convex ℝ (acceptable H K O x) := by
  intro D hD E hE a b _ _ hab
  constructor
  · intro h w
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,hD.1 h w,hE.1 h w,← add_smul,hab,one_smul]
  intro h
  rw [hD.2 h,hE.2 h,smul_zero,smul_zero,add_zero]

/-- Glue local inverses inside a bounded open set. Outside the compact
frequency set only the support condition has to be met. -/
theorem compact {K : Set ℝ} (hK : IsCompact K)
    (smooth : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (gain : ∀ x ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ‖w‖ ≤ c*‖H x w‖) :
    ∃ f : ℝ → Y →L[ℂ] W, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x ∈ K, ∀ w, f x (H x w) = w := by
  obtain ⟨O,ho,sub,bdd⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have loc (x : ℝ) : ∃ U ∈ 𝓝 x, ∃ f : ℝ → Y →L[ℂ] W,
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,Y →L[ℂ] W) ∞ f U ∧ ∀ y ∈ U, f y ∈ acceptable H K O y := by
    by_cases hx : x ∈ K
    · obtain ⟨c,hc,b⟩ := gain x hx
      obtain ⟨D,_,hd⟩ := (linear_recovery (H x).toLinearMap
        (LinearMap.id : W →ₗ[ℂ] W) hc).mpr b
      obtain ⟨U,hU,f,hf,good⟩ := neighborhood H (smooth x hx) D hd
      exact ⟨U ∩ O,inter_mem hU (ho.mem_nhds (sub hx)),f,
        (hf.mono inter_subset_left).contMDiffOn,fun y hy =>
          ⟨fun _ => good y hy.1,fun h => (h hy.2).elim⟩⟩
    exact ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun _ hy => ⟨fun h => (hy h).elim,fun _ => rfl⟩⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,ℝ) (n:=⊤)
    (convex H K O) loc
  refine ⟨f,f.contMDiff.contDiff,?_,fun x hx => (hf x).1 hx⟩
  have s : Function.support (⇑f) ⊆ O := by
    intro x h
    by_contra he
    exact h ((hf x).2 he)
  exact bdd.of_isClosed_subset (isClosed_tsupport _) (closure_mono s)

#print axioms neighborhood
#print axioms convex
#print axioms compact
end
end Sampling.Smooth
