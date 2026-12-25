import Projection

open Set Filter Topology Sampling.Projection Sampling.Recurrence
open scoped BoundedContinuousFunction
namespace Sampling.TailRecovery
noncomputable section
variable {T : Type*} [AddCommGroup T] [LinearOrder T] [TopologicalSpace T]
    {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def band (S : Set (T →ᵇ W)) : Set (T →ᵇ W) :=
  closure (Submodule.span ℂ S : Set (T →ᵇ W))

variable (S : Set (T →ᵇ W)) (R : (T →ᵇ W) →L[ℂ] (T →ᵇ Y))

def fits (p : T →ᵇ W) (y : T →ᵇ Y) :=
  p ∈ band S ∧ Tendsto (fun t => y t - R p t) atTop (𝓝 0)

/-- A Lipschitz inverse on attainable records, with no linearity assumption. -/
def stable : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ p q y z,
  fits S R p y → fits S R q z → dist p q ≤ c * dist y z

/-- A single bounded linear inverse on the entire space of profiles plus transients. -/
def decodes : Prop := ∃ D : data T Y →L[ℂ] (T →ᵇ W), ∀ p y, fits S R p y →
  ∃ h : y ∈ data T Y, D ⟨y,h⟩ = p

omit [AddCommGroup T] [LinearOrder T] in
theorem image {U : Set (T →ᵇ Y)} (m : ∀ x ∈ S, R x ∈ U) :
    ∀ x ∈ band S, R x ∈ band U := by
  intro x hx
  refine map_mem_closure R.continuous hx ?_
  have h : Submodule.span ℂ S ≤ (Submodule.span ℂ U).comap R.toLinearMap :=
    Submodule.span_le.mpr fun s hs => Submodule.subset_span (m s hs)
  exact fun y hy => h hy

omit [LinearOrder T] in
theorem profile (m : ∀ x ∈ S, R x ∈ profiles T Y) :
    ∀ x ∈ band S, R x ∈ profiles T Y :=
  fun x hx => uniform (S:=(profiles T Y : Set (T →ᵇ Y))) (Subset.refl _)
    (image S R m x hx)

omit [AddCommGroup T] [LinearOrder T] in
theorem inverse (D : (T →ᵇ Y) →L[ℂ] (T →ᵇ W)) (left : ∀ x ∈ S, D (R x) = x) :
    ∀ x ∈ band S, D (R x) = x := by
  let A := D.comp R - ContinuousLinearMap.id ℂ (T →ᵇ W)
  have sub : Submodule.span ℂ S ≤ A.ker :=
    Submodule.span_le.mpr fun x hx => sub_eq_zero.mpr (left x hx)
  intro x hx
  have h : x ∈ (A.ker : Set (T →ᵇ W)) :=
    closure_minimal (show (Submodule.span ℂ S : Set (T →ᵇ W)) ⊆ A.ker from sub)
      A.isClosed_ker hx
  exact sub_eq_zero.mp (show D (R x) - x = 0 from h)

variable [IsOrderedAddMonoid T]

theorem construct (m : ∀ x ∈ S, R x ∈ profiles T Y)
    (D : (T →ᵇ Y) →L[ℂ] (T →ᵇ W)) (left : ∀ x ∈ S, D (R x) = x) :
    decodes S R := by
  refine ⟨D.comp project,fun p y h => ?_⟩
  have hp : tracks y (R p) := ⟨profile S R m _ h.1,h.2⟩
  have hy : y ∈ data T Y := ⟨_,hp⟩
  refine ⟨hy,?_⟩
  rw [ContinuousLinearMap.comp_apply,project_eq _ hp,inverse S R D left _ h.1]

omit [IsOrderedAddMonoid T] in
theorem sufficient (d : decodes S R) : stable S R := by
  obtain ⟨D,h⟩ := d
  refine ⟨‖D‖,norm_nonneg D,fun p q y z a b => ?_⟩
  obtain ⟨hy,ey⟩ := h p y a
  obtain ⟨hz,ez⟩ := h q z b
  have r := D.le_opNorm (⟨y,hy⟩ - ⟨z,hz⟩)
  rw [map_sub,ey,ez] at r
  rw [dist_eq_norm,dist_eq_norm]
  exact r

omit [IsOrderedAddMonoid T] in
theorem necessary (h : stable S R) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ S, ‖x‖ ≤ c*‖R x‖ := by
  obtain ⟨c,hc,b⟩ := h
  refine ⟨c,hc,fun x hx => ?_⟩
  have z : (0 : T →ᵇ W) ∈ band S := subset_closure (Submodule.zero_mem _)
  have a := b x 0 (R x) 0 ⟨subset_closure (Submodule.subset_span hx),by simp⟩
    ⟨z,by simp⟩
  rwa [dist_zero_right,dist_zero_right] at a

#print axioms image
#print axioms profile
#print axioms inverse
#print axioms construct
#print axioms sufficient
#print axioms necessary
end
end Sampling.TailRecovery

