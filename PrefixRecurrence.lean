import Progress

/-! Proposition 8.3. A monic recurrence of order m is encoded by
X^m - ∑_{j<m} a j X^j. Only indices strictly below m are coefficients.
No state-space realization or finite-dimensionality assumption on V. -/
open Finset
namespace Sampling.Prefix
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Recurs (y : ℕ → V) (m : ℕ) (a : ℕ → K) : Prop :=
  ∀ n, y (n+m) = ∑ j ∈ range m, a j • y (n+j)

def Fits (y : ℕ → V) (r m : ℕ) (a : ℕ → K) : Prop :=
  ∀ n < r, y (n+m) = ∑ j ∈ range m, a j • y (n+j)

def BoundedOrder (K : Type*) [Field K] [Module K V] (y : ℕ → V) (r : ℕ) : Prop :=
  ∃ d ≤ r, ∃ a : ℕ → K, Recurs y d a

/-- Even when the known order is less than r, the residual is forced
to vanish everywhere by the first r equations. -/
theorem test {y : ℕ → V} {r : ℕ} (h : BoundedOrder K y r) (m : ℕ) (b : ℕ → K) :
    Fits y r m b ↔ Recurs y m b := by
  refine ⟨?_, fun ht n _ => ht n⟩
  intro fit n
  obtain ⟨d,dr,a,ha⟩ := h
  unfold Recurs at ha
  let z (n : ℕ) := y (n+m) - ∑ j ∈ range m, b j • y (n+j)
  have hz (k : ℕ) : z (k+d) = ∑ i ∈ range d, a i • z (k+i) := by
    unfold z
    simp only [show ∀ j, k+d+j = k+j+d by intro j; omega,ha,smul_sub,Finset.sum_sub_distrib,
      Finset.smul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [show k+m+i = k+i+m by omega]
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show k+j+i = k+i+j by omega,smul_comm (b j) (a i)]
  have init : ∀ i < d, z i = 0 := fun i hi => sub_eq_zero.mpr (fit i (hi.trans_le dr))
  exact sub_eq_zero.mp (zero_prefix d a z hz init n)
#print axioms test

/-- Equality of the first 2r values gives exactly the same finite tests. -/
theorem transport {y z : ℕ → V} {r m : ℕ} {a : ℕ → K}
    (same : ∀ i < 2*r, y i = z i) (hm : m ≤ r) (h : Fits y r m a) :
    Fits z r m a := by
  intro n hn
  rw [← same (n+m) (by omega),h n hn]
  exact sum_congr rfl fun i hi => by
    rw [same (n+i) (by have := mem_range.mp hi; omega)]
#print axioms transport

/-- The last nonzero coefficient of the difference, if present, would
give a monic recurrence of strictly lower degree. -/
theorem unique {y : ℕ → V} {m : ℕ} {a b : ℕ → K}
    (ha : Recurs y m a) (hb : Recurs y m b)
    (least : ∀ n (c : ℕ → K), Recurs y n c → m ≤ n) :
    ∀ i < m, a i = b i := by
  classical
  intro i hi
  by_contra ne
  let S := (range m).filter fun j => a j ≠ b j
  have nonempty : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ne⟩⟩
  let k := S.max' nonempty
  have hmem : k ∈ S := S.max'_mem nonempty
  obtain ⟨hm,hne⟩ := mem_filter.mp hmem
  have km := mem_range.mp hm
  have nz : a k-b k ≠ 0 := sub_ne_zero.mpr hne
  let c := fun j => (a k-b k)⁻¹ * (b j-a j)
  suffices small : Recurs y k c from (Nat.not_le.mpr km) (least k c small)
  intro n
  have eq : ∑ j ∈ range m, (b j - a j) • y (n+j) = 0 := by
    simp only [sub_smul,sum_sub_distrib,← ha n,← hb n,sub_self]
  have cut : ∑ j ∈ range (k+1), (b j - a j) • y (n+j) = 0 := by
    refine Eq.trans (sum_subset (range_mono (show k+1 ≤ m from km)) ?_) eq
    intro j hj hkj
    have e : a j = b j := by
      by_contra hne'
      have le : j ≤ k := S.le_max' j (mem_filter.mpr ⟨hj,hne'⟩)
      exact hkj (mem_range.mpr (by omega))
    rw [e,sub_self,zero_smul]
  rw [sum_range_succ,← neg_sub (a k) (b k),neg_smul,← sub_eq_add_neg,sub_eq_zero] at cut
  simp only [c,mul_smul,← Finset.smul_sum,cut,inv_smul_smul₀ nz]
#print axioms unique

/-- The finite problem selects an order and a coefficient list common
to every admissible continuation. At order zero the list is empty. -/
theorem reconstruct {y : ℕ → V} {r : ℕ} (h : BoundedOrder K y r) :
    ∃ m ≤ r, ∃ a : ℕ → K, Fits y r m a ∧
      (∀ j (b : ℕ → K), Fits y r j b → m ≤ j ∧ (j = m → ∀ i < m, a i = b i)) ∧
      ∀ z : ℕ → V, BoundedOrder K z r → (∀ i < 2*r, y i = z i) →
        Recurs z m a ∧
        ∀ j (b : ℕ → K), Recurs z j b → m ≤ j ∧ (j = m → ∀ i < m, a i = b i) := by
  classical
  have existsOrder : ∃ d, ∃ a : ℕ → K, Recurs y d a := by
    obtain ⟨d,_,p⟩ := h
    exact ⟨d,p⟩
  let m := Nat.find existsOrder
  obtain ⟨a,ha⟩ := Nat.find_spec existsOrder
  have least : ∀ j (b : ℕ → K), Recurs y j b → m ≤ j :=
    fun _ b hb => Nat.find_min' existsOrder ⟨b,hb⟩
  have mr : m ≤ r := by
    obtain ⟨d,dr,b,hb⟩ := h
    exact (least d b hb).trans dr
  have fit : Fits y r m a := (test h m a).mpr ha
  have optimal : ∀ j (b : ℕ → K), Fits y r j b → m ≤ j ∧ (j = m → ∀ i < m, a i = b i) := by
    intro j b f
    have rb := (test h j b).mp f
    refine ⟨least j b rb,?_⟩
    rintro rfl
    exact unique ha rb least
  refine ⟨m,mr,a,fit,optimal,?_⟩
  intro z hz same
  refine ⟨(test hz m a).mp (transport same mr fit),?_⟩
  intro j b hb
  by_cases small : j ≤ r
  · exact optimal j b (transport (fun i hi => (same i hi).symm) small ((test hz j b).mpr hb))
  · exact ⟨by omega,fun eq => (small (eq ▸ mr)).elim⟩
#print axioms reconstruct

theorem zero_order : Recurs (fun _ => (0:V)) 0 (fun _ => (0:K)) ∧
    ∀ y : ℕ → V, Recurs y 0 (fun _ => (0:K)) → ∀ n, y n = 0 := by
  simp [Recurs]
#print axioms zero_order
end
end Sampling.Prefix
