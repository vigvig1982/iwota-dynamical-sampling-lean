import Blocks

open Filter Set Topology
open scoped Classical
open Sampling.Scales Sampling.Blocks
namespace Sampling.Tails
noncomputable section

variable (g : ℕ → ℕ → ℝ)

def small (k p n : ℕ) : Prop :=
  p < n ∧ ∀ U V : Finset ℕ, (∀ i ∈ U, i < p) → (∀ j ∈ V, n ≤ j) →
    ∑ i ∈ U, ∑ j ∈ V, g i j ≤ ((1/2:ℝ)^k)^2

variable (nn : ∀ i j, 0 ≤ g i j) (sm : ∀ i, Summable (g i))

include nn sm in
theorem next_exists (k p : ℕ) : ∃ n, small g k p n := by
  have hs (S : Finset ℕ) : Summable fun j => ∑ i ∈ S, g i j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (sm i).add ih
  obtain ⟨T,ht⟩ := (hs (Finset.range p)).vanishing
    (gt_mem_nhds (by positivity : (0:ℝ) < ((1/2:ℝ)^k)^2))
  refine ⟨p + T.sup id + 1,by omega,?_⟩
  intro U V hU hV
  have dis : Disjoint V T := by
    apply Finset.disjoint_left.mpr
    intro j hj h
    have b : j ≤ T.sup id := Finset.le_sup (f:=id) h
    have := hV j hj
    omega
  rw [Finset.sum_comm]
  have b : (∑ j ∈ V, ∑ i ∈ Finset.range p, g i j) < ((1/2:ℝ)^k)^2 := ht V dis
  exact le_trans (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun i h => Finset.mem_range.mpr (hU i h))
      (fun i _ _ => nn i j)) b.le

def cuts : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => Nat.find (next_exists g nn sm k (cuts (k+1)))

include nn sm in
theorem cut_spec (k : ℕ) :
    small g k (cuts g nn sm (k+1)) (cuts g nn sm (k+2)) ∧
    ∀ n, small g k (cuts g nn sm (k+1)) n → cuts g nn sm (k+2) ≤ n := by
  rw [cuts]
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

include nn sm in
theorem increasing : StrictMono (cuts g nn sm) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [cuts]
  | succ k => exact (cut_spec g nn sm k).1.1

include nn sm in
theorem located (i : ℕ) : ∃ k, i < cuts g nn sm (k+1) :=
  ⟨i,lt_of_lt_of_le (Nat.lt_succ_self _) ((increasing g nn sm).id_le (i+1))⟩

def index (i : ℕ) := Nat.find (located g nn sm i)

include nn sm in
theorem index_spec (i : ℕ) :
    cuts g nn sm (index g nn sm i) ≤ i ∧ i < cuts g nn sm (index g nn sm i + 1) := by
  refine ⟨?_, Nat.find_spec (located g nn sm i)⟩
  generalize h : index g nn sm i = k
  cases k with
  | zero => simp [cuts]
  | succ k =>
    by_contra! bad
    have h' : index g nn sm i ≤ k := Nat.find_min' (located g nn sm i) bad
    omega

include nn sm in
theorem rectangle {a b : ℕ} (h : a+2 ≤ b) (U V : Finset ℕ)
    (hu : ∀ i ∈ U, index g nn sm i = a) (hv : ∀ j ∈ V, index g nn sm j = b) :
    ∑ i ∈ U, ∑ j ∈ V, g i j ≤ ((1/2:ℝ)^(b-a-2))^2 := by
  let k := b - 2
  have ha : a ≤ k := by omega
  have hb : k+2 = b := by omega
  apply le_trans _ (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k)
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show b-a-2 ≤ k by omega)) 2)
  apply (cut_spec g nn sm k).1.2 U V
  · intro i hi
    have q := (index_spec g nn sm i).2
    rw [hu i hi] at q
    exact q.trans_le ((increasing g nn sm).monotone (by omega))
  intro j hj
  have q := (index_spec g nn sm j).1
  rwa [hv j hj,← hb] at q

def envelope (M : ℝ) (d : ℕ) := if d < 2 then M else (1/2:ℝ)^(d-2)

theorem nonneg {M : ℝ} (hm : 0 ≤ M) (d : ℕ) : 0 ≤ envelope M d := by
  unfold envelope
  split <;> positivity

theorem summable (M : ℝ) : Summable (envelope M) := by
  apply (summable_nat_add_iff 2).mp
  simpa [envelope] using (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num))

theorem weighted (M : ℝ) : HasSum (fun d : ℕ => (d:ℝ)*envelope M d) (M+6) := by
  let f := fun d : ℕ => (d:ℝ)*envelope M d
  have hs : HasSum (fun d : ℕ => f (d+2)) 6 := by
    have s := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2:ℝ)‖ < 1)).add
      ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 2)
    norm_num at s
    simpa [f,envelope,add_mul] using s
  have smf := (summable_nat_add_iff 2).mp hs.summable
  have h : ∑' d, f d = M+6 := by
    rw [smf.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr smf).tsum_eq_zero_add]
    change f 0 + (f 1 + ∑' d, f (d+2)) = M+6
    rw [hs.tsum_eq]
    simp [f,envelope]
  exact h ▸ smf.hasSum

#print axioms next_exists
#print axioms cut_spec
#print axioms increasing
#print axioms located
#print axioms index_spec
#print axioms rectangle
#print axioms nonneg
#print axioms summable
#print axioms weighted
end
end Sampling.Tails
