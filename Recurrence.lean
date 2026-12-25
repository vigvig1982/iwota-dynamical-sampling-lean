import Progress

open Set Filter Topology
open scoped BoundedContinuousFunction
namespace Sampling.Recurrence
noncomputable section

variable {T : Type*} [AddCommGroup T]

/-- A precompact family of translates gives a finite colouring, even for
a metric-valued signal. No continuity of the labelling of shifts is needed. -/
theorem precompact {M V : Type*} [MetricSpace M] [MetricSpace V] (p : T → V)
    (a : T → M) (h : TotallyBounded (range a))
    (le : ∀ i j t, dist (p (t+i)) (p (t+j)) ≤ dist (a i) (a j)) :
    TranslateNet p := by
  classical
  intro ε he
  obtain ⟨s,hs,sub⟩ := Metric.totallyBounded_iff.mp h (ε/2) (half_pos he)
  have cov (i : T) : ∃ y : s, dist (a i) y.val < ε/2 := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (sub (mem_range_self i))
    obtain ⟨hy',b⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,hy'⟩,b⟩
  letI := hs.fintype
  choose f hf using cov
  refine ⟨_,fun i => Fintype.equivFin s (f i),fun i j e t => ?_⟩
  have eq : f i = f j := (Fintype.equivFin s).injective e
  apply (le i j t).trans
  have hi := hf i
  rw [eq] at hi
  exact (dist_triangle_right _ _ (f j).val).trans (by linarith [hf j])

variable [TopologicalSpace T]

theorem bohr {V : Type*} [MetricSpace V] (p : T →ᵇ V) [ContinuousAdd T]
    (h : TotallyBounded (range fun i : T =>
      p.compContinuous ⟨fun t => t+i,continuous_id.add continuous_const⟩)) :
    TranslateNet p :=
  precompact p _ h fun i j t => BoundedContinuousFunction.dist_coe_le_dist
    (f:=p.compContinuous ⟨fun t => t+i,continuous_id.add continuous_const⟩)
    (g:=p.compContinuous ⟨fun t => t+j,continuous_id.add continuous_const⟩) t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem zero : TranslateNet (0 : T →ᵇ E) := by
  exact fun _ he => ⟨1,fun _ => 0,fun _ _ _ _ => by simpa using he.le⟩

omit [NormedSpace ℂ E] in
theorem add {p q : T →ᵇ E} (hp : TranslateNet p) (hq : TranslateNet q) :
    TranslateNet (p+q : T →ᵇ E) := by
  intro ε he
  obtain ⟨m,c,hc⟩ := hp _ (half_pos he)
  obtain ⟨n,d,hd⟩ := hq _ (half_pos he)
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_,fun t => e (c t,d t),fun i j eq t => ?_⟩
  have pair := e.injective eq
  exact (dist_add_add_le (p (t+i)) (q (t+i)) (p (t+j)) (q (t+j))).trans
    ((add_le_add (hc i j (congrArg Prod.fst pair) t)
      (hd i j (congrArg Prod.snd pair) t)).trans (by linarith))

theorem smul {p : T →ᵇ E} (hp : TranslateNet p) (z : ℂ) :
    TranslateNet (z • p : T →ᵇ E) := by
  intro ε he
  obtain ⟨m,c,hc⟩ := hp (ε / (‖z‖+1)) (by positivity)
  refine ⟨m,c,fun i j e t => ?_⟩
  apply (dist_smul_le z (p (t+i)) (p (t+j))).trans
  have b := (le_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp (hc i j e t)
  nlinarith [dist_nonneg (x:=p (t+i)) (y:=p (t+j))]

def profiles (T E : Type*) [AddCommGroup T] [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℂ E] : Submodule ℂ (T →ᵇ E) where
  carrier := {p | TranslateNet p}
  zero_mem' := zero
  add_mem' := fun hp hq => add hp hq
  smul_mem' := fun c _ hp => smul hp c

theorem closed : IsClosed (profiles T E : Set (T →ᵇ E)) := by
  apply isClosed_of_closure_subset
  intro p hp ε he
  obtain ⟨q,hq,d⟩ := Metric.mem_closure_iff.mp hp (ε/3) (by positivity)
  obtain ⟨m,c,hc⟩ := (show TranslateNet q from hq) (ε/3) (by positivity)
  refine ⟨m,c,fun i j e t => ?_⟩
  have b (s : T) : dist (p s) (q s) < ε/3 :=
    (BoundedContinuousFunction.dist_coe_le_dist s).trans_lt d
  apply (dist_triangle4 _ (q (t+i)) (q (t+j)) _).trans
  rw [dist_comm (q (t+j)) (p (t+j))]
  linarith [b (t+i),b (t+j),hc i j e t]

theorem character (p : T →ᵇ E) (χ : T → ℂ)
    (u : ∀ i, ‖χ i‖ = 1) (tr : ∀ i t, p (t+i) = χ i • p t) :
    p ∈ profiles T E := by
  have h : TotallyBounded (range fun i => χ i • p) := by
    refine ((isCompact_closedBall (0:ℂ) 1).image
      (continuous_id.smul (continuous_const (y:=p)))).totallyBounded.subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨χ i,by simp [Metric.mem_closedBall,u],rfl⟩
  apply precompact p _ h
  intro i j t
  rw [tr,tr]
  exact BoundedContinuousFunction.dist_coe_le_dist (f:=χ i • p) (g:=χ j • p) t

theorem uniform {S : Set (T →ᵇ E)} (h : S ⊆ profiles T E) :
    closure (Submodule.span ℂ S : Set (T →ᵇ E)) ⊆ profiles T E :=
  closure_minimal (Submodule.span_le.mpr h :
    Submodule.span ℂ S ≤ profiles T E) closed

#print axioms precompact
#print axioms bohr
#print axioms zero
#print axioms add
#print axioms smul
#print axioms closed
#print axioms character
#print axioms uniform
end
end Sampling.Recurrence

