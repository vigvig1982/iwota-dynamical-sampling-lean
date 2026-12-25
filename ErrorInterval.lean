import Progress

/-! Proposition 4.12. Nonlinear observation, arbitrary metric target,
extended errors (including infinity), arbitrary deterministic rules. -/
open scoped ENNReal
namespace Sampling.Deterministic
noncomputable section

variable {X Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MetricSpace W]

def modulus (A : X → Y) (P : X → W) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ z : X, ⨆ _ : ‖A x - A z‖ ≤ r, edist (P x) (P z)

def worst (A : X → Y) (P : X → W) (δ : ℝ) (F : Y → W) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ y : Y, ⨆ _ : ‖y - A x‖ ≤ δ, edist (P x) (F y)

def minimax (A : X → Y) (P : X → W) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ F : Y → W, worst A P δ F

theorem lower (A : X → Y) (P : X → W) (δ : ℝ) :
    modulus A P (2*δ) / 2 ≤ minimax A P δ := by
  refine le_iInf fun F => ?_
  apply (ENNReal.div_le_iff (by norm_num) (by simp)).mpr
  rw [mul_two]
  refine iSup_le fun x => iSup_le fun z => iSup_le fun he => ?_
  have mid : ∃ y, ‖y-A x‖ ≤ δ ∧ ‖y-A z‖ ≤ δ := by
    let y := (2:ℝ)⁻¹ • (A x+A z)
    have a : y - A z = (2:ℝ)⁻¹ • (A x-A z) := by
      apply (smul_right_injective Y (by norm_num : (2:ℝ) ≠ 0))
      dsimp only [y]
      rw [smul_sub,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
        smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),two_smul]
      abel
    have b : ‖y-A z‖ ≤ δ := by
      rw [a,norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    have c : ‖y-A x‖ ≤ δ := by
      have eq : y - A x = -(y-A z) := by
        rw [show y-A x = (y-A z) - (A x-A z) by abel]
        have e : A x - A z = (2:ℝ) • (y-A z) := by
          rw [a,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
        rw [e,two_smul]
        abel
      rwa [eq,norm_neg]
    exact ⟨y,c,b⟩
  obtain ⟨y,hx,hz⟩ := mid
  apply (edist_triangle (P x) (F y) (P z)).trans
  rw [edist_comm (F y)]
  exact add_le_add (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hx le_rfl)))
    (le_iSup_of_le z (le_iSup_of_le y (le_iSup_of_le hz le_rfl)))
#print axioms lower

omit [NormedSpace ℝ Y] in
/-- Choose any feasible parameter at each consistent observation. -/
theorem feasible_rule [Nonempty W] (A : X → Y) (P : X → W) (δ : ℝ) :
    ∃ F : Y → W, worst A P δ F ≤ modulus A P (2*δ) := by
  classical
  have sel (y : Y) : ∃ w : W, ∀ x, ‖y - A x‖ ≤ δ → edist (P x) w ≤ modulus A P (2*δ) := by
    by_cases hy : ∃ z, ‖y-A z‖ ≤ δ
    · obtain ⟨z,hz⟩ := hy
      refine ⟨P z, fun x hx => ?_⟩
      have close : ‖A x - A z‖ ≤ 2*δ := by
        rw [norm_sub_rev] at hx
        linarith [norm_sub_le_norm_sub_add_norm_sub (A x) y (A z)]
      exact le_iSup_of_le x (le_iSup_of_le z (le_iSup_of_le close le_rfl))
    · exact ⟨Classical.arbitrary W, fun x h => (hy ⟨x,h⟩).elim⟩
  choose F hf using sel
  exact ⟨F, iSup_le fun x => iSup_le fun y => iSup_le fun h => hf y x h⟩
#print axioms feasible_rule

theorem error_interval [Nonempty W] (A : X → Y) (P : X → W) (δ : ℝ) :
    modulus A P (2*δ) / 2 ≤ minimax A P δ ∧
    minimax A P δ ≤ modulus A P (2*δ) := by
  obtain ⟨F,hF⟩ := feasible_rule A P δ
  exact ⟨lower A P δ, iInf_le_of_le F hF⟩
#print axioms error_interval
end
end Sampling.Deterministic
