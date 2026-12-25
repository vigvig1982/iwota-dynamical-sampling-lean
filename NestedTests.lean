import Progress

/-! Theorem 3.4. Row sets can be chosen simultaneously and nested.
When the index is the ordered set of sample times and bounded initial
segments are finite, we can choose downward-closed prefixes. -/
open Finset
open scoped InnerProductSpace
namespace Sampling.Nested
noncomputable section
variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Tests (e : ℕ → H) (v : I → H) (a B : ℝ) (F : ℕ → Finset I) : Prop :=
    (∀ n (G : Finset I) (c : ℕ → ℂ),
      ∑ i ∈ G, ‖∑ j ∈ range n, c j * ⟪v i,e j⟫_ℂ‖^2 ≤ B * ∑ j ∈ range n, ‖c j‖^2) ∧
    ∀ n (c : ℕ → ℂ), a * ∑ j ∈ range n, ‖c j‖^2 ≤
      ∑ i ∈ F n, ‖∑ j ∈ range n, c j * ⟪v i,e j⟫_ℂ‖^2

theorem enlarge {e : ℕ → H} {v : I → H} {a B : ℝ} {F G : ℕ → Finset I}
    (t : Tests e v a B F) (h : ∀ n, F n ⊆ G n) : Tests e v a B G :=
  ⟨t.1,fun n c => (t.2 n c).trans
    (sum_le_sum_of_subset_of_nonneg (h n) (fun _ _ _ => sq_nonneg _))⟩
#print axioms enlarge

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

theorem finite_tests (e : ℕ → H) (orth : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (v : I → H) :
    SumFrame (fun i x => ‖⟪v i,x⟫_ℂ‖^2) ↔
    ∃ (a B : ℝ) (F : ℕ → Finset I), 0 < a ∧ 0 < B ∧ Monotone F ∧ Tests e v a B F := by
  classical
  rw [finite_matrices_iff e orth hd v]
  constructor
  · rintro ⟨a,B,ha,hB,up,lo⟩
    choose f hf using lo
    let F (n : ℕ) := (range (n+1)).biUnion fun i => f (range i)
    refine ⟨a,B,F,ha,hB,?_,fun n => up (range n),?_⟩
    · intro n m nm i hi
      obtain ⟨k,hk,hi⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨k,mem_range.mpr (by have := mem_range.mp hk; omega),hi⟩
    · intro n c
      apply (hf (range n) c).trans
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),hi⟩)
        (fun _ _ _ => sq_nonneg _)
  rintro ⟨a,B,F,ha,hB,_,up,lo⟩
  have pad (S : Finset ℕ) (c : ℕ → ℂ) :
      let n := S.sup id + 1
      let d := fun j => if j ∈ S then c j else 0
      (∑ j ∈ range n, ‖d j‖^2) = (∑ j ∈ S, ‖c j‖^2) ∧
      ∀ i, (∑ j ∈ range n, d j * ⟪v i,e j⟫_ℂ) = (∑ j ∈ S, c j * ⟪v i,e j⟫_ℂ) := by
    intro n d
    have sub : S ⊆ range n := fun j h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h))
    constructor
    · rw [← sum_subset sub (f := fun j => ‖d j‖^2) (by intro j _ hj; simp [d,hj])]
      exact sum_congr rfl (fun j hj => by simp [d,hj])
    · intro i
      rw [← sum_subset sub (f := fun j => d j * ⟪v i,e j⟫_ℂ) (by intro j _ hj; simp [d,hj])]
      exact sum_congr rfl (fun j hj => by simp [d,hj])
  refine ⟨a,B,ha,hB,?_,?_⟩
  · intro S G c
    have t := up (S.sup id + 1) G (fun j => if j ∈ S then c j else 0)
    simp_rw [(pad S c).1,(pad S c).2] at t
    exact t
  · intro S
    refine ⟨F (S.sup id + 1),fun c => ?_⟩
    have t := lo (S.sup id + 1) (fun j => if j ∈ S then c j else 0)
    simp_rw [(pad S c).1,(pad S c).2] at t
    exact t
#print axioms finite_tests

theorem initial_tests [LinearOrder I] (localFin : ∀ i : I, (Set.Iic i).Finite)
    (e : ℕ → H) (orth : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (v : I → H) :
    SumFrame (fun i x => ‖⟪v i,x⟫_ℂ‖^2) ↔
    ∃ (a B : ℝ) (F : ℕ → Finset I), 0 < a ∧ 0 < B ∧ Monotone F ∧
      (∀ n i j, j ∈ F n → i ≤ j → i ∈ F n) ∧ Tests e v a B F := by
  rw [finite_tests e orth hd v]
  constructor
  · rintro ⟨a,B,F,ha,hB,hmono,h⟩
    let G := fun n => (F n).biUnion fun i => (localFin i).toFinset
    have mem (n : ℕ) (i : I) : i ∈ G n ↔ ∃ j ∈ F n, i ≤ j := by simp [G]
    refine ⟨a,B,G,ha,hB,?_,?_,enlarge h (fun n i hi => (mem n i).mpr ⟨i,hi,le_rfl⟩)⟩
    · intro n m nm i hi
      obtain ⟨j,hj,le⟩ := (mem n i).mp hi
      exact (mem m i).mpr ⟨j,hmono nm hj,le⟩
    · intro n i j hj ij
      obtain ⟨k,hk,le⟩ := (mem n j).mp hj
      exact (mem n i).mpr ⟨k,hk,ij.trans le⟩
  · rintro ⟨a,B,F,ha,hB,hmono,_,h⟩
    exact ⟨a,B,F,ha,hB,hmono,h⟩
#print axioms initial_tests
end
end Sampling.Nested
