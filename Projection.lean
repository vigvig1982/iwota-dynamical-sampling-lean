import Recurrence

open Filter Set Topology Sampling.Recurrence
open scoped BoundedContinuousFunction
namespace Sampling.Projection
noncomputable section

variable {T : Type*} [AddCommGroup T] [LinearOrder T]
  [TopologicalSpace T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Agreement on the positive tail. There is no restriction on the negative half. -/
def tracks (y p : T →ᵇ E) : Prop :=
  p ∈ profiles T E ∧ Tendsto (fun t => y t - p t) atTop (𝓝 0)

variable {y z p q : T →ᵇ E}

theorem plus (h : tracks y p) (k : tracks z q) : tracks (y+z) (p+q) := by
  refine ⟨(profiles T E).add_mem h.1 k.1,?_⟩
  simpa only [BoundedContinuousFunction.add_apply,add_sub_add_comm,add_zero] using h.2.add k.2

theorem scale (h : tracks y p) (a : ℂ) : tracks (a • y) (a • p) := by
  refine ⟨(profiles T E).smul_mem a h.1,?_⟩
  simpa only [BoundedContinuousFunction.smul_apply,smul_sub,smul_zero] using h.2.const_smul a

theorem exact_data (hp : p ∈ profiles T E) : tracks p p := by
  exact ⟨hp,by simp⟩

def data (T E : Type*) [AddCommGroup T] [LinearOrder T] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] : Submodule ℂ (T →ᵇ E) where
  carrier := {y | ∃ p, tracks y p}
  zero_mem' := ⟨0,exact_data (profiles T E).zero_mem⟩
  add_mem' := by
    rintro y z ⟨p,h⟩ ⟨q,k⟩
    exact ⟨_,plus h k⟩
  smul_mem' := by
    rintro a y ⟨p,h⟩
    exact ⟨_,scale h a⟩

variable [IsOrderedAddMonoid T]

/-- No norm penalty for discarding a transient, even for one-sided observations. -/
theorem tail_bound (h : tracks y p) (k : tracks z q) {R : ℝ} (hr : 0 ≤ R)
    (b : ∀ᶠ t in atTop, dist (y t) (z t) ≤ R) : dist p q ≤ R := by
  apply (BoundedContinuousFunction.dist_le hr).mpr
  apply extract_profile h.1 k.1
  intro ε he
  filter_upwards [b,Metric.tendsto_nhds.mp h.2 _ (half_pos he),
    Metric.tendsto_nhds.mp k.2 _ (half_pos he)] with t bt ht kt
  rw [dist_zero_right,← dist_eq_norm,dist_comm] at ht
  rw [dist_zero_right,← dist_eq_norm] at kt
  exact (dist_triangle4 _ (y t) (z t) _).trans (by linarith)

theorem contractive (h : tracks y p) (k : tracks z q) : dist p q ≤ dist y z :=
  tail_bound h k dist_nonneg (Eventually.of_forall fun t =>
    BoundedContinuousFunction.dist_coe_le_dist t)

theorem unique (h : tracks y p) (k : tracks y q) : p = q :=
  dist_le_zero.mp ((contractive h k).trans (dist_self _).le)

def pick (u : data T E) := Classical.choose
  (show ∃ p, tracks u.val p from u.property)

omit [IsOrderedAddMonoid T] in
theorem picked (u : data T E) : tracks u.val (pick u) :=
  Classical.choose_spec (show ∃ p, tracks u.val p from u.property)

def project : data T E →L[ℂ] (T →ᵇ E) :=
  let P : data T E →ₗ[ℂ] (T →ᵇ E) := {
    toFun := pick
    map_add' := fun y z => unique (picked (y+z)) (plus (picked y) (picked z))
    map_smul' := fun a y => unique (picked (a • y)) (scale (picked y) a) }
  P.mkContinuous 1 (fun u => by
    have h := contractive (picked u) (exact_data (profiles T E).zero_mem)
    rw [dist_zero_right,dist_zero_right] at h
    rw [one_mul]
    exact h)

theorem project_eq (u : data T E) (hp : tracks u.val p) : project u = p :=
  unique (picked u) hp

theorem norm_le : ‖(project : data T E →L[ℂ] (T →ᵇ E))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  have h := contractive (picked u) (exact_data (profiles T E).zero_mem)
  rw [dist_zero_right,dist_zero_right] at h
  rw [one_mul]
  exact h

#print axioms plus
#print axioms scale
#print axioms exact_data
#print axioms tail_bound
#print axioms contractive
#print axioms unique
#print axioms picked
#print axioms project_eq
#print axioms norm_le
end
end Sampling.Projection

