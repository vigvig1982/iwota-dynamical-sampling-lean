import Localized
import Tails

open Set
open scoped InnerProductSpace lp
open Sampling.Columns Sampling.Localized Sampling.Scales Sampling.Tails
namespace Sampling.Adaptive
noncomputable section

variable {Y H I : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gram (y : ℕ → Y) (i j : ℕ) := ‖⟪y i,y j⟫_ℂ‖^2

theorem pos (y : ℕ → Y) (i j : ℕ) : 0 ≤ gram y i j := sq_nonneg _

def label (y : ℕ → Y) (h : ∀ i, Summable (gram y i)) :=
  index (gram y) (pos y) h

def diagonal (y : ℕ → Y) (r : ℕ → ℕ) (M : ℝ) : Prop :=
  ∀ k (U : Finset ℕ) c, (∀ i ∈ U, r i = k) → ‖mix y U c‖^2 ≤ M * mass U c

theorem decay (y : ℕ → Y) (h : ∀ i, Summable (gram y i))
    {M : ℝ} (hm : 0 ≤ M) (diag : diagonal y (label y h) M) :
    edge y (label y h) (envelope M) := by
  intro i j U V c hu hv
  rw [envelope]
  split
  · exact adjacent _ _ (mass_nn _ _) (mass_nn _ _) hm (diag i U c hu) (diag j V c hv)
  rename_i hn
  unfold offset at *
  by_cases hle : i ≤ j
  · rw [show i-j = 0 by omega,add_zero]
    exact Localized.rectangle y U V c (by positivity)
      (Tails.rectangle (gram y) (pos y) h (by omega : i+2 ≤ j) U V hu hv)
  rw [show j-i = 0 by omega,zero_add,norm_inner_symm,mul_comm (Real.sqrt (mass U c))]
  exact Localized.rectangle y V U c (by positivity)
    (Tails.rectangle (gram y) (pos y) h (by omega : j+2 ≤ i) V U hv hu)

/-- The choices of the successive cuts are forced by the Gram entries.
No decomposition, tail bound or off-diagonal estimate is supplied. -/
theorem adaptive_iff [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (e : ℕ → H) (o : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (v : I → H) :
    SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) ↔
    ∃ y : ℕ → ℓ²(I,ℂ), Matches e v y ∧
      ∃ (h : ∀ i, Summable (gram y i)) (M : ℝ), 0 ≤ M ∧
        diagonal y (label y h) M ∧ passes y (label y h) (2*(M+6)) := by
  constructor
  · intro fr
    obtain ⟨y,hy,st⟩ := from_frame o fr
    have h : ∀ i, Summable (gram y i) := rows st
    obtain ⟨a,B,_,hb,b⟩ := id st
    exact ⟨y,hy,h,B,hb.le,fun _ S c _ => (b S c).2,necessary st _ _⟩
  rintro ⟨y,hy,h,M,hm,diag,pass⟩
  apply to_frame o hd hy
  apply sufficient (label y h) (envelope M) (nonneg hm) (Tails.summable M)
    (weighted M).summable (decay y h hm diag)
  rwa [Blocks.moment,(weighted M).tsum_eq]

#print axioms pos
#print axioms decay
#print axioms adaptive_iff
end
end Sampling.Adaptive
