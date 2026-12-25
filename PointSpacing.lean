import Progress

/-! Theorem 5.3. Spacing and signed amplitudes, including the boundary.
Bin i represents (a + iβ, a + (i+1)β]. A nonzero sum in the bin
requires at least one event. Empty or cancelling bins are allowed. -/
open MeasureTheory Set Finset
namespace Sampling.Spacing
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] {L : ℕ}

def Admissible (a β γ : ℝ) (u : Fin L → V) : Prop :=
  ∃ E : Set ℝ, (∀ s ∈ E, ∀ t ∈ E, s ≠ t → γ ≤ |s-t|) ∧
    ∀ i, u i ≠ 0 → ∃ t ∈ E, t ∈ Ioc (a + i.val*β) (a + (i.val+1:ℝ)*β)

theorem sparse {a β γ : ℝ} (hb : 0 < β) (hg : 0 < γ)
    (size : 2*γ < L*(γ-2*β)) {u : Fin L → V} (h : Admissible a β γ u) :
    ∃ S : Finset (Fin L), 2*S.card < L ∧ ∀ i, i ∉ S → u i = 0 := by
  classical
  obtain ⟨E,sep,occ⟩ := h
  let S := Finset.univ.filter fun i => u i ≠ 0
  have mem (i) : i ∈ S ↔ u i ≠ 0 := by simp [S]
  have pick (i) : ∃ t, i ∈ S → t ∈ E ∧
      t ∈ Ioc (a + i.val*β) (a + (i.val+1:ℝ)*β) := by
    by_cases hi : i ∈ S
    · obtain ⟨t,ht,bin⟩ := occ i ((mem i).mp hi)
      exact ⟨t,fun _ => ⟨ht,bin⟩⟩
    exact ⟨0,fun h' => (hi h').elim⟩
  choose t ht using pick
  have ordered (i j) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) : t i < t j := by
    have step : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from lt)
    exact (ht i hi).2.2.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right step hb.le) a).trans_lt
      (ht j hj).2.1)
  refine ⟨S,clean_majority S t γ β a L hg hb.le size ?_ ?_,?_⟩
  · intro i hi j hj ne
    apply sep _ (ht i hi).1 _ (ht j hj).1
    rcases lt_or_gt_of_ne ne with hlt|hgt
    · exact (ordered i j hi hj hlt).ne
    · exact (ordered j i hj hi hgt).ne'
  · intro i hi
    have bound : (i.val:ℝ)+1 ≤ (L:ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ L from i.isLt)
    obtain ⟨lo,up⟩ := (ht i hi).2
    exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) lo.le,
      up.trans (add_le_add_right (mul_le_mul_of_nonneg_right bound hb.le) a)⟩
  · intro i hi
    by_contra ne
    exact hi ((mem i).mpr ne)
#print axioms sparse

def Uniform (V : Type*) [NormedAddCommGroup V] (β γ : ℝ) (L : ℕ) : Prop :=
  ∀ (a D σ : ℝ) (y b b' u u' : Fin L → V),
    Admissible a β γ u → Admissible a β γ u' →
    (∀ i j, ‖b i - b j‖ ≤ D) → (∀ i j, ‖b' i - b' j‖ ≤ D) →
    (∀ i, ‖y i - b i - u i‖ ≤ 2*σ) → (∀ i, ‖y i - b' i - u' i‖ ≤ 2*σ) →
    ∀ i, ‖u i - u' i‖ ≤ 2*D + 8*σ

/-- One integer suffices simultaneously at all scales with ratio q. -/
theorem by_ratio (V : Type*) [NormedAddCommGroup V] {q : ℝ} (hq : 2 < q) :
    ∃ L : ℕ, 0 < L ∧ ∀ β γ : ℝ, 0 < β → γ/β = q → Uniform V β γ L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*q/(q-2))
  have hp : 0 < (L:ℝ) := lt_trans (div_pos (by linarith) (by linarith)) hL
  have sz := (div_lt_iff₀ (by linarith : 0 < q-2)).mp hL
  refine ⟨L,by exact_mod_cast hp,?_⟩
  intro β γ hb he a D σ y b b' u u' hu hv db db' fit fit' i
  have eq := (div_eq_iff hb.ne').mp he
  have hg : 0 < γ := eq.symm ▸ (mul_pos (by linarith : 0 < q) hb)
  have size : 2*γ < L*(γ-2*β) := by
    rw [eq]
    linarith [mul_lt_mul_of_pos_right sz hb]
  obtain ⟨S,hs,su⟩ := sparse hb hg size hu
  obtain ⟨T,ht,sv⟩ := sparse hb hg size hv
  have small : S.card + T.card < Fintype.card (Fin L) := by rw [Fintype.card_fin]; omega
  have h := burst_stability S T small y b b' u u' D (2*σ) su sv db db' fit fit' i
  linarith
#print axioms by_ratio

/-- Exact scalar grid readings for identity dynamics, initial state z and
midpoint events. The sum runs over the completed bins. -/
def record (β z : ℝ) (f : ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  z + (∫ t in (0:ℝ)..(n:ℝ)*β, f t) + ∑ j ∈ Finset.range n, u j

def Collision (β γ : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ R : ℝ,
    ∃ (f : ℝ → ℝ) (u v : ℕ → ℝ),
      Continuous f ∧ (∀ s t, |f s-f t| ≤ K*|s-t|) ∧
      BinGap β γ u ∧ BinGap β γ v ∧
      (∃ N : ℕ, ∀ n ≥ N, u n = 0 ∧ v n = 0) ∧
      (∀ z, record β z 0 u = record β z f v) ∧ R ≤ |u 0-v 0|

theorem collision {β γ : ℝ} (hb : 0 < β) (hg : γ ≤ 2*β) : Collision β γ := by
  intro K hk R
  obtain ⟨f,u,v,hf,lip,gu,gv,fin,inc,dis⟩ := spacing_collision hb hk hg R
  refine ⟨f,u,v,hf,lip,gu,gv,fin,fun z => ?_,dis⟩
  funext n
  have joined : ∑ j ∈ Finset.range n, u j =
      (∫ t in (0:ℝ)..(n:ℝ)*β, f t) + ∑ j ∈ Finset.range n, v j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,inc n,Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable 0 ((n:ℝ)*β)) (hf.intervalIntegrable ((n:ℝ)*β) (((n:ℝ)+1)*β))]
      ring
  unfold record
  rw [joined]
  simp [add_assoc]
#print axioms collision

theorem threshold (V : Type*) [NormedAddCommGroup V] {β γ : ℝ} (hb : 0 < β) :
    (2*β < γ → ∃ L : ℕ, 0 < L ∧ ∀ b g : ℝ, 0 < b → g/b = γ/β → Uniform V b g L) ∧
    (γ ≤ 2*β → Collision β γ) :=
  ⟨fun hg => by_ratio V ((lt_div_iff₀ hb).mpr hg),collision hb⟩
#print axioms threshold
end
end Sampling.Spacing
