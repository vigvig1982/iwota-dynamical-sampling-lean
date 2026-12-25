import Progress
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set
open scoped InnerProductSpace
namespace Sampling.Gram
noncomputable section
variable {H E I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def gram (V : E →L[ℂ] H) := (ContinuousLinearMap.adjoint V).comp V

/-- The unique preimage orthogonal to the null space of a map, after
orthogonal projection onto its range. This definition includes zero rank. -/
def pinv (G : E →L[ℂ] E) (b : E) :=
  let S := LinearMap.range G.toLinearMap
  let y := S.starProjection b
  let p := Classical.choose (show y ∈ S from S.starProjection_apply_mem b)
  p - (LinearMap.ker G.toLinearMap).starProjection p

theorem pinv_spec (G : E →L[ℂ] E) (b : E) :
    G (pinv G b) = (LinearMap.range G.toLinearMap).starProjection b ∧
    pinv G b ∈ (LinearMap.ker G.toLinearMap)ᗮ := by
  let S := LinearMap.range G.toLinearMap
  let K := LinearMap.ker G.toLinearMap
  let p := Classical.choose (show S.starProjection b ∈ S from S.starProjection_apply_mem b)
  have e : G p = S.starProjection b :=
    Classical.choose_spec (show S.starProjection b ∈ S from S.starProjection_apply_mem b)
  have z : G (K.starProjection p) = 0 := K.starProjection_apply_mem p
  exact ⟨show G (p - K.starProjection p) = _ by rw [map_sub,z,sub_zero,e],
    Submodule.sub_starProjection_mem_orthogonal (K := K) p⟩

theorem gram_solve (V : E →L[ℂ] H) (x : H) :
    V (pinv (gram V) (ContinuousLinearMap.adjoint V x)) =
      (LinearMap.range V.toLinearMap).starProjection x := by
  let S := LinearMap.range V.toLinearMap
  let b := ContinuousLinearMap.adjoint V x
  obtain ⟨c,hc⟩ := S.starProjection_apply_mem x
  change V c = S.starProjection x at hc
  have sol : gram V c = b := by
    apply ext_inner_left ℂ
    intro y
    have eq : ⟪V y,x-S.starProjection x⟫_ℂ = 0 :=
      (S.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal (K := S) x) _ ⟨y,rfl⟩
    rw [inner_sub_right,sub_eq_zero] at eq
    rw [gram,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,hc]
    exact eq.symm.trans (ContinuousLinearMap.adjoint_inner_right V y x).symm
  have hx : b ∈ LinearMap.range (gram V).toLinearMap := ⟨c,sol⟩
  have e := (pinv_spec (gram V) b).1.trans (Submodule.starProjection_eq_self_iff.mpr hx)
  let z := pinv (gram V) b - c
  have h : gram V z = 0 := by unfold z; rw [map_sub,e,sol,sub_self]
  have nz : V z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪z,gram V z⟫_ℂ = 0
    rw [h,inner_zero_right]
  rw [← hc]
  exact sub_eq_zero.mp ((map_sub V _ _).symm.trans nz)


theorem pinv_unique (G : E →L[ℂ] E) (b c : E)
    (hc : G c = (LinearMap.range G.toLinearMap).starProjection b)
    (hk : c ∈ (LinearMap.ker G.toLinearMap)ᗮ) :
    c = pinv G b := by
  obtain ⟨he,ho⟩ := pinv_spec G b
  have hm : c - pinv G b ∈ LinearMap.ker G.toLinearMap := by
    change G (c - pinv G b) = 0
    rw [map_sub,hc,he,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_mem _ hk ho) _ hm

def energy (V : E →L[ℂ] H) (x : H) : ℝ :=
  let b := ContinuousLinearMap.adjoint V x
  (⟪b,pinv (gram V) b⟫_ℂ).re

theorem residual (V : E →L[ℂ] H) (x : H) :
    ‖x - (LinearMap.range V.toLinearMap).starProjection x‖ ^ 2 + energy V x = ‖x‖ ^ 2 := by
  let S := LinearMap.range V.toLinearMap
  let p := S.starProjection x
  have ho : ⟪p,x-p⟫_ℂ = 0 :=
    (S.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal (K := S) x)
      _ (S.starProjection_apply_mem x)
  have eq : ⟪x,p⟫_ℂ = ⟪p,p⟫_ℂ := by
    have e := inner_eq_zero_symm.mp ho
    rwa [inner_sub_left,sub_eq_zero] at e
  simp only [energy, ContinuousLinearMap.adjoint_inner_left, gram_solve]
  change ‖x-p‖ ^ 2 + (⟪x,p⟫_ℂ).re = _
  rw [norm_sub_sq (𝕜 := ℂ),eq]
  have hn : (⟪p,p⟫_ℂ).re = ‖p‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) p
  change ‖x‖ ^ 2 - 2 * (⟪p,p⟫_ℂ).re + ‖p‖ ^ 2 + (⟪p,p⟫_ℂ).re = _
  rw [hn]
  ring


def synth (v : I → H) (F : Finset I) : EuclideanSpace ℂ F →L[ℂ] H :=
  ∑ i : F, (EuclideanSpace.proj i).smulRight (v i)

omit [CompleteSpace H] in
theorem synth_sum (v : I → H) (F : Finset I) (c : EuclideanSpace ℂ F) :
    synth v F c = ∑ i : F, c i • v i := by
  simp only [synth, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

omit [CompleteSpace H] in
theorem finite_spans (v : I → H) (x : H) :
    x ∈ Submodule.span ℂ (range v) ↔
    ∃ F : Finset I, x ∈ LinearMap.range (synth v F).toLinearMap := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    refine ⟨c.support, WithLp.toLp 2 (fun i : c.support => c i.val), ?_⟩
    rw [ContinuousLinearMap.coe_coe, synth_sum]
    exact Finset.sum_attach c.support (fun i => c i • v i)
  · rintro ⟨F,c,rfl⟩
    rw [ContinuousLinearMap.coe_coe, synth_sum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,rfl⟩)

omit [CompleteSpace H] in
theorem residual_le (V : E →L[ℂ] H) (x y : H)
    (hy : y ∈ LinearMap.range V.toLinearMap) :
    ‖x - (LinearMap.range V.toLinearMap).starProjection x‖ ≤ ‖x - y‖ := by
  let S := LinearMap.range V.toLinearMap
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (range fun z : S => ‖x - z.val‖) from
    ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,hy⟩ : S)


/-- A least-upper-bound test with no rank or Bessel hypothesis. -/
theorem complete_iff (e : J → H) (unit : ∀ j, ‖e j‖ = 1)
    (total : Dense (Submodule.span ℂ (range e) : Set H)) (v : I → H) :
    Dense (Submodule.span ℂ (range v) : Set H) ↔
    ∀ j, IsLUB (range fun F : Finset I => energy (synth v F) (e j)) 1 := by
  let S := Submodule.span ℂ (range v)
  let R (F : Finset I) := LinearMap.range (synth v F).toLinearMap
  have iden (j : J) (F : Finset I) :
      ‖e j - (R F).starProjection (e j)‖^2 + energy (synth v F) (e j) = 1 := by
    simpa only [unit, one_pow] using residual (synth v F) (e j)
  constructor
  · intro hd j
    constructor
    · rintro _ ⟨F,rfl⟩
      change energy (synth v F) (e j) ≤ 1
      linarith [iden j F, sq_nonneg ‖e j - (R F).starProjection (e j)‖]
    intro t ht
    by_contra! lt
    have h : 0 < Real.sqrt (1-t) := Real.sqrt_pos.mpr (sub_pos.mpr lt)
    obtain ⟨y,hy,disty⟩ := Metric.mem_closure_iff.mp (hd (e j)) _ h
    obtain ⟨F,hF⟩ := (finite_spans v y).mp hy
    rw [dist_eq_norm] at disty
    have h1 := sq_lt_sq₀ (norm_nonneg _) h.le |>.mpr ((residual_le _ (e j) y hF).trans_lt disty)
    rw [Real.sq_sqrt (sub_nonneg.mpr lt.le)] at h1
    have h2 : energy (synth v F) (e j) ≤ t := ht ⟨F,rfl⟩
    change ‖e j - (R F).starProjection (e j)‖^2 < _ at h1
    linarith [iden j F]
  intro test
  have contain : Submodule.span ℂ (range e) ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨_,⟨F,rfl⟩,hF,_⟩ :=
      (test j).exists_between (show 1-ε^2 < 1 from sub_lt_self _ (by positivity))
    refine ⟨(R F).starProjection (e j), (finite_spans v _).mpr
      ⟨F,(R F).starProjection_apply_mem _⟩, ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) he.le]
    linarith [iden j F]
  intro x
  exact closure_minimal contain S.isClosed_topologicalClosure (total x)

#print axioms pinv_spec
#print axioms gram_solve
#print axioms pinv_unique
#print axioms residual
#print axioms synth_sum
#print axioms finite_spans
#print axioms residual_le
#print axioms complete_iff
end
end Sampling.Gram

