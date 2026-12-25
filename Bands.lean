import TailRecovery
import Transfer
import Discrete

open Filter Set Topology Sampling.Recurrence Sampling.TailRecovery Sampling.Convolver
open scoped BoundedContinuousFunction ContDiff
namespace Sampling.Bands
noncomputable section

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def gain (H : ℝ → W →L[ℂ] Y) (K : Set ℝ) := ∃ c : ℝ, 0 ≤ c ∧
  ∀ a ∈ K, ∀ w, ‖w‖ ≤ c*‖H a w‖

theorem wave_add (a t s : ℝ) : wave a (t+s) = wave a t * wave a s := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [CompleteSpace W] in
theorem real_profile (a : ℝ) (w : W) : tone a w ∈ profiles ℝ W := by
  apply character _ (wave a) (norm_wave a)
  intro i t
  change wave a (t+i) • w = wave a i • wave a t • w
  rw [wave_add,mul_comm,mul_smul]

omit [CompleteSpace W] in
theorem integer_profile (a : ℝ) (w : W) : Discrete.signal a w ∈ profiles ℤ W := by
  let z := fun n : ℤ => fourier n (a : UnitAddCircle)
  apply character _ z (fun _ => Circle.norm_coe _)
  intro i t
  change fourier (t+i) (a : UnitAddCircle) • w =
    fourier i (a : UnitAddCircle) • fourier t (a : UnitAddCircle) • w
  rw [fourier_add,mul_comm,mul_smul]

def realTones (K : Set ℝ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Set (ℝ →ᵇ W) := {p | ∃ a ∈ K, ∃ w, p = tone a w}

theorem continuous (H : ℝ → W →L[ℂ] Y) (K : Set ℝ) (hk : IsCompact K)
    (sm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (R : (ℝ →ᵇ W) →L[ℂ] (ℝ →ᵇ Y))
    (h : ∀ a ∈ K, ∀ w, R (tone a w) = tone a (H a w)) :
    (stable (realTones K W) R ↔ gain H K) ∧
    (decodes (realTones K W) R ↔ gain H K) := by
  have nec : stable (realTones K W) R → gain H K := by
    intro b
    obtain ⟨c,hc,hb⟩ := necessary _ _ b
    refine ⟨c,hc,fun a ha w => ?_⟩
    have e := hb _ ⟨a,ha,w,rfl⟩
    rwa [h a ha w,pure_norm,pure_norm] at e
  have suff : gain H K → decodes (realTones K W) R := by
    intro g
    obtain ⟨D,d⟩ := (Transfer.criterion H K hk sm).mpr g
    apply construct _ _ _ D
    · rintro _ ⟨a,ha,w,rfl⟩
      rw [h a ha]
      exact d (tone a (H a w),tone a w) (subset_closure (Submodule.subset_span
        (show _ ∈ Transfer.tones H K from ⟨a,ha,w,rfl⟩)))
    rintro _ ⟨a,ha,w,rfl⟩
    rw [h a ha]
    exact real_profile _ _
  exact ⟨⟨nec,fun g => sufficient _ _ (suff g)⟩,
    ⟨fun d => nec (sufficient _ _ d),suff⟩⟩

def integerTones (K : Set ℝ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Set (ℤ →ᵇ W) := {p | ∃ a ∈ K, ∃ w, p = Discrete.signal a w}

theorem discrete (H : ℝ → W →L[ℂ] Y) (K : Set ℝ) (hk : IsCompact K)
    (sub : K ⊆ Icc 0 1) (per : ∀ a ∈ K, H (a-1) = H a)
    (sm : ∀ x ∈ Discrete.expanded K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (R : (ℤ →ᵇ W) →L[ℂ] (ℤ →ᵇ Y))
    (h : ∀ a ∈ K, ∀ w, R (Discrete.signal a w) = Discrete.signal a (H a w)) :
    (stable (integerTones K W) R ↔ gain H K) ∧
    (decodes (integerTones K W) R ↔ gain H K) := by
  have nec : stable (integerTones K W) R → gain H K := by
    intro b
    obtain ⟨c,hc,hb⟩ := necessary _ _ b
    refine ⟨c,hc,fun a ha w => ?_⟩
    have e := hb _ ⟨a,ha,w,rfl⟩
    rwa [h a ha w,Discrete.signal_norm,Discrete.signal_norm] at e
  have suff : gain H K → decodes (integerTones K W) R := by
    intro g
    obtain ⟨D,d⟩ := (Discrete.criterion H K hk sub per sm).mpr g
    apply construct _ _ _ D
    · rintro _ ⟨a,ha,w,rfl⟩
      rw [h a ha]
      exact d (Discrete.signal a (H a w),Discrete.signal a w) (subset_closure (Submodule.subset_span
        (show _ ∈ Discrete.tones H K from ⟨a,ha,w,rfl⟩)))
    rintro _ ⟨a,ha,w,rfl⟩
    rw [h a ha]
    exact integer_profile _ _
  exact ⟨⟨nec,fun g => sufficient _ _ (suff g)⟩,
    ⟨fun d => nec (sufficient _ _ d),suff⟩⟩

#print axioms wave_add
#print axioms real_profile
#print axioms integer_profile
#print axioms continuous
#print axioms discrete
end
end Sampling.Bands

