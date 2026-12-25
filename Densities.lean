import Progress
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology Finset
namespace Sampling.Density
noncomputable section
open scoped Classical

def selected (n : ℕ) := ∃ k : ℕ, 4^k ≤ n ∧ n ≤ 2*4^k
def block (k : ℕ) := Finset.Icc (4^k) (2*4^k : ℕ)
def blocks (k : ℕ) := (range (k+1)).biUnion block
def count (n : ℕ) := ((range (n+1)).filter selected).card

theorem window {R : ℝ} (h : 1 ≤ R) :
    ∃ S : Finset ℕ, R ≤ S.card ∧ ∀ n ∈ S, selected n ∧ R ≤ n ∧ (n:ℝ) ≤ 8*R := by
  have ex : ∃ k : ℕ, R ≤ (4:ℝ)^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<4)
    exact ⟨k,hk.le⟩
  let k := Nat.find ex
  have lo : R ≤ (4:ℝ)^k := Nat.find_spec ex
  have hi : (4:ℝ)^k ≤ 4*R := by
    by_cases a : k = 0
    · rw [a,pow_zero];linarith
    have m : k-1 < Nat.find ex := Nat.sub_lt (Nat.pos_of_ne_zero a) zero_lt_one
    have p : (4:ℝ)^(k-1) < R := lt_of_not_ge (Nat.find_min ex m)
    have eq : (4:ℝ)^k = 4^(k-1)*4 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    linarith
  refine ⟨block k,?_,?_⟩
  · have c : (block k).card = 4^k+1 := by unfold block;rw [Nat.card_Icc];omega
    rw [c];push_cast; linarith
  intro n hn
  obtain ⟨l,u⟩ := mem_Icc.mp hn
  have b : (n:ℝ) ≤ 2*(4:ℝ)^k := by exact_mod_cast u
  exact ⟨⟨k,l,u⟩,lo.trans (by exact_mod_cast l),by linarith⟩
#print axioms window

theorem gap (k n : ℕ) (a : 2*4^k ≤ n) (b : n < 4^(k+1)) :
    (range (n+1)).filter selected = blocks k := by
  ext x
  simp only [mem_filter,mem_range,blocks,mem_biUnion,block,mem_Icc,selected]
  constructor
  · rintro ⟨hx,j,hj⟩
    refine ⟨j,?_,hj⟩
    by_contra! h
    have := pow_le_pow_right₀ (by norm_num : (1:ℕ)≤4) h
    omega
  · rintro ⟨j,hj,hx⟩
    have := pow_le_pow_right₀ (by norm_num : (1:ℕ)≤4) (Nat.le_of_lt_succ hj)
    exact ⟨by omega,j,hx⟩
#print axioms gap

theorem size (k : ℕ) : 3*(blocks k).card + 1 = 4^(k+1)+3*(k+1) := by
  induction k with
  | zero => norm_num [blocks,block,Nat.card_Icc]
  | succ k ih =>
    have eq : blocks (k+1) = block (k+1) ∪ blocks k := by
      unfold blocks; rw [range_add_one];ext x;simp
    have dis : Disjoint (block (k+1)) (blocks k) := by
      rw [disjoint_left]
      intro x hx h
      obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h
      have := pow_le_pow_right₀ (by norm_num : (1:ℕ)≤4) (Nat.le_of_lt_succ (mem_range.mp hj))
      have e := (mem_Icc.mp hx).1
      have f := (mem_Icc.mp hx').2
      rw [pow_succ] at e
      have p : 0 < (4:ℕ)^k := by positivity
      omega
    rw [eq,card_union_of_disjoint dis,block,Nat.card_Icc,pow_succ 4 (k+1)]
    omega
#print axioms size

def density (n : ℕ) := (count n:ℝ)/n

theorem limits :
    Tendsto (fun k : ℕ => density (2*4^k)) atTop (𝓝 (2/3)) ∧
    Tendsto (fun k : ℕ => density (4^(k+1)-1)) atTop (𝓝 (1/3)) ∧
    ¬ ∃ l, Tendsto density atTop (𝓝 l) := by
  have small : Tendsto (fun k : ℕ => (1:ℝ)/4^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<4)
  have slow : Tendsto (fun k : ℕ => (k:ℝ)/4^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<4)
  have normed : Tendsto (fun k : ℕ => ((blocks k).card:ℝ)/4^k) atTop (𝓝 (4/3)) := by
    have h := ((slow.const_mul 3).add ((small.const_mul 2).add_const 4)).div_const 3
    norm_num at h
    refine h.congr fun k => ?_
    have e : (3:ℝ)*(blocks k).card + 1 = 4^(k+1)+3*((k:ℝ)+1) := by exact_mod_cast size k
    rw [pow_succ] at e
    field_simp
    linarith
  have front (k : ℕ) : 2*4^k < (4:ℕ)^(k+1) := by
    rw [pow_succ]; have : 0 < (4:ℕ)^k := by positivity
    omega
  have first : Tendsto (fun k : ℕ => density (2*4^k)) atTop (𝓝 (2/3)) := by
    have e := normed.div_const 2
    rw [show (4:ℝ)/3/2=2/3 by norm_num] at e
    refine e.congr fun k => ?_
    rw [density,count,gap k _ le_rfl (front k)]
    push_cast
    ring
  have second : Tendsto (fun k : ℕ => density (4^(k+1)-1)) atTop (𝓝 (1/3)) := by
    have e := normed.div (small.const_sub 4) (by norm_num)
    rw [show (4:ℝ)/3/(4-0)=1/3 by norm_num] at e
    refine e.congr fun k => ?_
    have h := front k
    rw [density,count,gap k _ (by omega) (by omega),Nat.cast_sub (by omega)]
    push_cast
    simp only [Pi.div_apply]
    rw [pow_succ,show (4:ℝ)-1/4^k = (4^k*4-1)/4^k by field_simp,div_div_div_cancel_right₀ (by positivity)]
  refine ⟨first,second,?_⟩
  rintro ⟨l,h⟩
  have big := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<4)
  have e1 : Tendsto (fun k : ℕ => 2*4^k) atTop atTop :=
    tendsto_atTop_mono (fun k => show (4:ℕ)^k ≤ 2*4^k by omega) big
  have e2 : Tendsto (fun k : ℕ => 4^(k+1)-1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_sub_one_of_lt (front k)) e1
  have eq := (tendsto_nhds_unique first (h.comp e1)).trans
    (tendsto_nhds_unique second (h.comp e2)).symm
  norm_num at eq
#print axioms limits
end
end Sampling.Density
