import Progress

/-! IWOTA, results 4.3, 4.6, 6.1. All operators and decoders in this
file are complex-linear. The fixed point argument preserves the norm bound. -/
open Filter Topology Finset
open scoped NNReal
namespace Sampling.ComplexRecovery

section Blocks
variable {P Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem complex_response (F : P → P) (B : Y →L[ℂ] P)
    (ρ : ℝ≥0) (hρ : ρ < 1) (hf : LipschitzWith ρ F) :
    ∃ X : Y → P, (∀ w, X w = F (X w) + B w) ∧
      (∀ w v, ‖X w - X v‖ ≤ ‖B‖ * ‖w-v‖ / (1-(ρ:ℝ))) ∧
      (∀ w p, F p + B w = p → p = X w) := by
  let A := fun w p => F p + B w
  have ha (w : Y) : ContractingWith ρ (A w) := by
    refine ⟨hρ,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    simpa only [A,dist_eq_norm,add_sub_add_right_eq_sub] using hf.dist_le_mul u v
  let X := fun w => ContractingWith.fixedPoint (A w) (ha w)
  refine ⟨X,fun w => (ha w).fixedPoint_isFixedPt.symm,?_,
    fun w p hp => (ha w).fixedPoint_unique hp⟩
  intro w v
  rw [← dist_eq_norm]
  refine (ha w).dist_fixedPoint_fixedPoint_of_dist_le' (A v)
    (ha w).fixedPoint_isFixedPt (ha v).fixedPoint_isFixedPt ?_
  intro p
  change dist (F p + B w) (F p + B v) ≤ _
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← map_sub]
  exact B.le_opNorm (w-v)
#print axioms complex_response
end Blocks

section Criterion
variable {X W Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Theorem 4.3, with the same sharp admissible bounds K over ℂ. -/
theorem block_criterion (S : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (D : W →L[ℂ] Y) (hs : ‖S‖ < 1) {K : ℝ} (hk : 0 ≤ K) :
    (∃ R : Y →L[ℂ] W, ‖R‖ ≤ K ∧
      ∀ (x : ℕ → X) (u : ℕ → W) (p : W), (∀ n, x (n+1) = S (x n)+B (u n)) →
      Tendsto u atTop (𝓝 p) → ∃ y : Y,
        Tendsto (fun n => C (x n)+D (u n)) atTop (𝓝 y) ∧ R y = p) ↔
    ∀ x p, x = S x+B p → ‖p‖ ≤ K*‖C x+D p‖ := by
  constructor
  · rintro ⟨R,le,h⟩ z p hz
    obtain ⟨y,hy,hp⟩ := h (fun _ => z) (fun _ => p) p (fun _ => hz) tendsto_const_nhds
    have eq : y = C z + D p := tendsto_nhds_unique hy tendsto_const_nhds
    have bound := (R.le_opNorm y).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
    rwa [hp,eq] at bound
  intro low
  obtain ⟨Z,fixed,_,unique⟩ := complex_response S B ‖S‖₊
    (show ‖S‖₊ < 1 from hs) S.lipschitz
  let J : W →ₗ[ℂ] X := {
    toFun := Z
    map_add' := by
      intro v w
      symm
      apply unique
      rw [map_add,map_add,add_add_add_comm,← fixed,← fixed]
    map_smul' := by
      intro a v
      change Z (a • v) = a • Z v
      symm
      apply unique
      rw [map_smul,map_smul,← smul_add,← fixed]
    }
  let T := C.toLinearMap.comp J + D.toLinearMap
  obtain ⟨R,hR,e⟩ := (linear_recovery T (LinearMap.id : W →ₗ[ℂ] W) hk).mpr
    (fun p => low (Z p) p (fixed p))
  refine ⟨R,hR,?_⟩
  intro x u p recu hu
  have vanish : Tendsto (fun n => ‖B (u n) - B p‖) atTop (𝓝 0) := by
    simpa using (((B.continuous.tendsto p).comp hu).sub_const (B p)).norm
  have step (n : ℕ) : ‖x (n+1)-Z p‖ ≤ ‖S‖ * ‖x n-Z p‖ + ‖B (u n)-B p‖ := by
    have id : x (n+1)-Z p = S (x n-Z p)+(B (u n)-B p) := by
      rw [recu,map_sub,← add_sub_add_comm,← fixed]
    rw [id]
    exact (norm_add_le _ _).trans (add_le_add (S.le_opNorm _) le_rfl)
  have tx : Tendsto x atTop (𝓝 (Z p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact decaying_input _ _ (norm_nonneg _) hs (fun n => norm_nonneg _) step vanish
  exact ⟨T p,((C.continuous.tendsto _).comp tx).add ((D.continuous.tendsto _).comp hu),e p⟩
#print axioms block_criterion
end Criterion

section Profiles
variable {H P Y D : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Proposition 6.1. The history variable is unrestricted. -/
theorem realizable_profiles (obs : H → P → D)
    (Q : D →L[ℂ] Y) (J : Y →L[ℂ] D) (T : P →L[ℂ] Y)
    (limitProfile : ∀ h p, Q (obs h p) = T p)
    (realize : ∀ p, ∃ h, obs h p = J (T p)) :
    (∃ R : D →L[ℂ] P, ∀ h p, R (obs h p) = p) ↔
    (∃ L : Y →L[ℂ] P, ∀ p, L (T p) = p) := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R.comp J, fun p => ?_⟩
    obtain ⟨h, hh⟩ := realize p
    rw [ContinuousLinearMap.comp_apply, ← hh]
    exact hR h p
  · rintro ⟨L, hL⟩
    exact ⟨L.comp Q, fun h p => by rw [ContinuousLinearMap.comp_apply, limitProfile, hL]⟩
#print axioms realizable_profiles
end Profiles

section Filter
variable {H P Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Corollary 4.6, at every shift of the original trajectory. -/
theorem shifted_filter (m : ℕ) (A : H →L[ℂ] H) (B : P →L[ℂ] H)
    (C : H →L[ℂ] Y) (L : ℕ → Y →L[ℂ] P) (Q : ℕ → H →L[ℂ] P)
    (start : Q 0 = 0) (stop : Q (m+1) = 0)
    (row : ∀ j ≤ m, ∀ v, L j (C v) = Q j v - Q (j+1) (A v))
    (tap : ∀ j ≤ m, ∀ u, Q (j+1) (B u) = if j = 0 then u else 0)
    (x : ℕ → H) (w : ℕ → P) (dyn : ∀ n, x (n+1) = A (x n) + B (w n)) :
    ∀ n : ℕ, ∑ j ∈ range (m+1), L j (C (x (n+j))) = w n := by
  intro n
  have h : ∀ j ∈ range (m+1), L j (C (x (n+j))) =
      (Q j (x (n+j)) - Q (j+1) (x (n+j+1))) + (if j = 0 then w (n+j) else 0) := by
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [row j hj', dyn, map_add, tap j hj']
    abel
  rw [sum_congr rfl h, sum_add_distrib]
  have elim := Finset.sum_range_sub' (fun j => Q j (x (n+j))) (m+1)
  simp only [← Nat.add_assoc] at elim
  rw [elim]
  simp [start, stop]
#print axioms shifted_filter

theorem full_state (A : H →L[ℂ] H) (x w : ℕ → H)
    (dyn : ∀ n, x (n+1) = A (x n) + (ContinuousLinearMap.id ℂ H) (w n)) :
    ∀ n, x (n+1) - A (x n) = w n := by
  intro n
  rw [dyn, add_sub_cancel_left]
  rfl
#print axioms full_state
end Filter
end Sampling.ComplexRecovery
