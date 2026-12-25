import Progress

open Filter Topology Sampling.Filters
open scoped BoundedContinuousFunction
namespace Sampling.Causal
noncomputable section
variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] X) (B : W →L[ℂ] X)

def term (p : ℤ →ᵇ W) (t : ℤ) (n : ℕ) := (A^n) (B (p (t-1-(n:ℤ))))
def state (p : ℤ →ᵇ W) (t : ℤ) := ∑' n, term A B p t n

omit [CompleteSpace X] in
theorem majorant (p : ℤ →ᵇ W) (t : ℤ) (n : ℕ) :
    ‖term A B p t n‖ ≤ ‖A^n‖ * (‖B‖ * ‖p‖) := by
  apply ((A^n).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm _) (norm_nonneg _))) (norm_nonneg _)

variable {A}

theorem summable (ha : spectralRadius ℂ A < 1) (p : ℤ →ᵇ W) (t : ℤ) :
    Summable (term A B p t) :=
  Summable.of_norm_bounded ((stable_powers ha).mul_right (‖B‖*‖p‖)) (majorant A B p t)

theorem estimate (ha : spectralRadius ℂ A < 1) (p : ℤ →ᵇ W) (t : ℤ) :
    ‖state A B p t‖ ≤ ((∑' n : ℕ, ‖A^n‖)*‖B‖)*‖p‖ := by
  rw [mul_assoc,← tsum_mul_right]
  have hs : Summable (fun n => ‖term A B p t n‖) :=
    ((stable_powers ha).mul_right (‖B‖*‖p‖)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (majorant A B p t)
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (majorant A B p t) hs ((stable_powers ha).mul_right _))

theorem step (ha : spectralRadius ℂ A < 1) (p : ℤ →ᵇ W) (t : ℤ) :
    state A B p (t+1) = A (state A B p t) + B (p t) := by
  have s := A.hasSum (summable B ha p t).hasSum
  have e : (fun n => term A B p (t+1) (n+1)) = fun n => A (term A B p t n) := by
    funext n
    simp only [term,pow_succ',ContinuousLinearMap.mul_apply,Int.natCast_add,Int.natCast_one]
    rw [show t+1-1-((n:ℤ)+1) = t-1-n by omega]
  unfold state
  rw [(summable B ha p (t+1)).tsum_eq_zero_add,e,s.tsum_eq,add_comm]
  simp [term]

theorem operator (ha : spectralRadius ℂ A < 1) (C : X →L[ℂ] Y) :
    ∃ R : (ℤ →ᵇ W) →L[ℂ] (ℤ →ᵇ Y), ∀ p t, R p t = C (state A B p t) := by
  let d := (∑' n : ℕ, ‖A^n‖)*‖B‖
  have b (p : ℤ →ᵇ W) (t : ℤ) : ‖C (state A B p t)‖ ≤ (‖C‖*d)*‖p‖ := by
    rw [mul_assoc]
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (estimate B ha p t) (norm_nonneg _))
  let L : (ℤ →ᵇ W) →ₗ[ℂ] (ℤ →ᵇ Y) := {
    toFun p := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun t => C (state A B p t)) _ (b p)
    map_add' := by
      intro p q
      ext1 t
      change C (state A B (p+q) t) = C (state A B p t)+C (state A B q t)
      rw [← map_add]
      have e : term A B (p+q) t = fun n => term A B p t n + term A B q t n := by
        funext n
        simp [term]
      unfold state
      rw [e,(summable B ha p t).tsum_add (summable B ha q t)]
    map_smul' := by
      intro a p
      ext1 t
      change C (state A B (a • p) t) = a • C (state A B p t)
      simp only [state,term,BoundedContinuousFunction.smul_apply,map_smul,tsum_const_smul''] }
  have hn : 0 ≤ ∑' n : ℕ, ‖A^n‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hd : 0 ≤ d := mul_nonneg hn (norm_nonneg _)
  have bd (p) : ‖L p‖ ≤ (‖C‖*d)*‖p‖ :=
    (BoundedContinuousFunction.norm_le
      (mul_nonneg (mul_nonneg (norm_nonneg C) hd) (norm_nonneg _))).mpr (b p)
  exact ⟨L.mkContinuous _ bd,fun _ _ => rfl⟩

theorem transient (ha : spectralRadius ℂ A < 1) {u : ℤ →ᵇ W}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (state A B u) atTop (𝓝 0) := by
  have a (n : ℕ) : Tendsto (fun t => term A B u t n) atTop (𝓝 (0:X)) := by
    have ht : Tendsto (fun t : ℤ => t-1-(n:ℤ)) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa [Function.comp_def,term] using
      ((A^n).continuous.tendsto _).comp ((B.continuous.tendsto _).comp (hu.comp ht))
  have lim := tendsto_tsum_of_dominated_convergence
    (f:=fun t n => term A B u t n) (g:=fun _ => (0:X))
    ((stable_powers ha).mul_right (‖B‖*‖u‖)) a
    (Eventually.of_forall (majorant A B u))
  simpa [state] using lim

theorem initial (ha : spectralRadius ℂ A < 1) (u : ℤ →ᵇ W)
    (x : ℤ → X) (hx : ∀ t, 0 ≤ t → x (t+1) = A (x t) + B (u t)) :
    Tendsto (fun t => x t - state A B u t) atTop (𝓝 0) := by
  have e (n : ℕ) : x n - state A B u n = (A^n) (x 0 - state A B u 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,hx _ (by positivity),step B ha,add_sub_add_right_eq_sub,
        ← map_sub,ih,pow_succ',ContinuousLinearMap.mul_apply]
  have ht : Tendsto (fun t : ℤ => t.toNat) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b:ℤ)] with t ht
    omega
  apply ((stable_decay ha (x 0 - state A B u 0)).comp ht).congr'
  filter_upwards [eventually_ge_atTop (0:ℤ)] with t ht'
  simpa [Function.comp_def,Int.toNat_of_nonneg ht'] using (e t.toNat).symm

theorem limit (ha : spectralRadius ℂ A < 1) (C : X →L[ℂ] Y)
    (R : (ℤ →ᵇ W) →L[ℂ] (ℤ →ᵇ Y)) (hr : ∀ p t, R p t = C (state A B p t))
    (u p : ℤ →ᵇ W) (hu : Tendsto (fun t => u t - p t) atTop (𝓝 0))
    (x : ℤ → X) (hx : ∀ t, 0 ≤ t → x (t+1) = A (x t) + B (u t)) :
    Tendsto (fun t => C (x t) - R p t) atTop (𝓝 0) := by
  have a := (C.continuous.tendsto _).comp (initial B ha u x hx)
  have b := (C.continuous.tendsto _).comp (transient B ha (u:=u-p) hu)
  rw [map_zero] at a b
  have h := a.add b
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with t
  simp only [Function.comp_apply,map_sub,← hr,map_sub,BoundedContinuousFunction.sub_apply,
    sub_add_sub_cancel]

#print axioms majorant
#print axioms summable
#print axioms estimate
#print axioms step
#print axioms operator
#print axioms transient
#print axioms initial
#print axioms limit
end
end Sampling.Causal

