import Progress
open Set MeasureTheory
open scoped InnerProductSpace
namespace Sampling.Pulse
noncomputable section
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedSpace ℝ H]

def mild (T : ℝ → H →L[ℂ] H) (η : ℝ → H) (z : H) (S : Finset J)
    (τ : J → ℝ) (f : J → H) (t : ℝ) :=
  T t z + (∫ s in (0:ℝ)..t, T (t-s) (η s)) +
  ∑ j ∈ S, if τ j ≤ t then T (t-τ j) (f j) else 0

/-- S is any finite list containing all events up to a+β. The open
left endpoint omits exactly the impulses already in the old state. -/
theorem split (T : ℝ → H →L[ℂ] H)
    (law : ∀ s ≥ 0, ∀ t ≥ 0, T (s+t) = (T s).comp (T t))
    (η : ℝ → H) (z : H) (S : Finset J) (τ : J → ℝ) (f : J → H)
    (a β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (integ : ∀ t ≥ 0, IntervalIntegrable (fun s => T (t-s) (η s)) volume 0 t) :
    mild T η z S τ f (a+β) = T β (mild T η z S τ f a) +
      (∫ s in (0:ℝ)..β, T (β-s) (η (a+s))) +
      ∑ j ∈ S, if τ j ∈ Ioc a (a+β) then T (a+β-τ j) (f j) else 0 := by
  have endp : a ≤ a+β := by linarith
  have e (s : ℝ) (hs : s ≤ a) : T (a+β-s) = (T β).comp (T (a-s)) := by
    rw [show a+β-s = β+(a-s) by ring,law β hb _ (by linarith)]
  have v := integ (a+β) (by linarith)
  have v₀ := v.mono_set (c:=0) (d:=a) (by
    rw [uIcc_of_le ha,uIcc_of_le (ha.trans endp)]
    exact Icc_subset_Icc le_rfl endp)
  have v₁ := v.mono_set (c:=a) (d:=a+β) (by
    rw [uIcc_of_le endp,uIcc_of_le (ha.trans endp)]
    exact Icc_subset_Icc ha le_rfl)
  have pre : (∫ s in (0:ℝ)..a, T (a+β-s) (η s)) =
      T β (∫ s in (0:ℝ)..a, T (a-s) (η s)) := by
    rw [← (T β).intervalIntegral_comp_comm (integ a ha)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha] at hs
    dsimp only
    rw [e s hs.2]
    rfl
  have post : (∫ s in a..a+β, T (a+β-s) (η s)) =
      ∫ s in (0:ℝ)..β, T (β-s) (η (a+s)) := by
    have p := intervalIntegral.integral_comp_add_left (a:=0) (b:=β)
      (fun s => T (a+β-s) (η s)) a
    simp only [add_zero,add_sub_add_left_eq_sub] at p
    exact p.symm
  have impulses : (∑ j ∈ S, if τ j ≤ a+β then T (a+β-τ j) (f j) else 0) =
      T β (∑ j ∈ S, if τ j ≤ a then T (a-τ j) (f j) else 0) +
      ∑ j ∈ S, if τ j ∈ Ioc a (a+β) then T (a+β-τ j) (f j) else 0 := by
    rw [map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : τ j ≤ a
    · simp [h,h.trans endp,mem_Ioc,not_lt.mpr h,e _ h]
    · simp [h,mem_Ioc,lt_of_not_ge h]
  have start : T (a+β) z = T β (T a z) := by rw [add_comm,law β hb a ha];rfl
  unfold mild
  rw [← intervalIntegral.integral_add_adjacent_intervals v₀ v₁,pre,post,impulses,start,
    map_add,map_add]
  abel
#print axioms split

/-- Adjoint prediction, in the convention linear in the state. -/
theorem paired (T : ℝ → H →L[ℂ] H)
    (law : ∀ s ≥ 0, ∀ t ≥ 0, T (s+t) = (T s).comp (T t))
    (η : ℝ → H) (z g : H) (S : Finset J) (τ : J → ℝ) (f : J → H)
    (a β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (integ : ∀ t ≥ 0, IntervalIntegrable (fun s => T (t-s) (η s)) volume 0 t)
    (bin : IntervalIntegrable (fun s => T (β-s) (η (a+s))) volume 0 β)
    (m n : ℂ) (σ : ℝ)
    (hm : ‖m - ⟪g,mild T η z S τ f (a+β)⟫_ℂ‖ ≤ σ)
    (hn : ‖n - ⟪(T β).adjoint g,mild T η z S τ f a⟫_ℂ‖ ≤ σ) :
    ∃ err : ℂ, ‖err‖ ≤ 2*σ ∧ m-n =
      (∑ j ∈ S, if τ j ∈ Ioc a (a+β) then ⟪g,T (a+β-τ j) (f j)⟫_ℂ else 0) +
      (∫ s in (0:ℝ)..β, ⟪g,T (β-s) (η (a+s))⟫_ℂ) + err := by
  rw [ContinuousLinearMap.adjoint_inner_left] at hn
  refine ⟨(m-⟪g,mild T η z S τ f (a+β)⟫_ℂ) - (n-⟪g,T β (mild T η z S τ f a)⟫_ℂ),
    (norm_sub_le _ _).trans (by linarith),?_⟩
  have eq := (innerSL ℂ g).intervalIntegral_comp_comm bin
  simp only [innerSL_apply_apply] at eq
  rw [eq,split T law η z S τ f a β ha hb integ,inner_add_right,inner_add_right,inner_sum]
  simp only [apply_ite (fun x => ⟪g,x⟫_ℂ),inner_zero_right]
  abel
#print axioms paired
end
end Sampling.Pulse
