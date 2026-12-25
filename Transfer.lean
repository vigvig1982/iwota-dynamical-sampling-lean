import Smooth
import Convolver

open Set Filter MeasureTheory FourierTransform
open scoped Topology BoundedContinuousFunction SchwartzMap ContDiff
open Sampling.Convolver
namespace Sampling.Transfer
noncomputable section

variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (H : ℝ → W →L[ℂ] Y) (K : Set ℝ)

def tones : Set ((ℝ →ᵇ Y) × (ℝ →ᵇ W)) :=
  {p | ∃ a ∈ K, ∃ w, p = (tone a (H a w),tone a w)}

/-- Uniform limits of pairs (observed profile, source profile) built by
taking linear combinations of the frequency responses. -/
def pairs := closure (Submodule.span ℂ (tones H K) : Set ((ℝ →ᵇ Y) × (ℝ →ᵇ W)))

omit [CompleteSpace Y] [CompleteSpace W] in
theorem extend (D : (ℝ →ᵇ Y) →L[ℂ] (ℝ →ᵇ W))
    (h : ∀ a ∈ K, ∀ w, D (tone a (H a w)) = tone a w) :
    ∀ p ∈ pairs H K, D p.1 = p.2 := by
  let A : ((ℝ →ᵇ Y) × (ℝ →ᵇ W)) →L[ℂ] (ℝ →ᵇ W) :=
    D.comp (ContinuousLinearMap.fst _ _ _) - ContinuousLinearMap.snd _ _ _
  have sub : Submodule.span ℂ (tones H K) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,w,rfl⟩
    exact sub_eq_zero.mpr (h a ha w)
  let S : Set ((ℝ →ᵇ Y) × (ℝ →ᵇ W)) := {p | D p.1 = p.2}
  have cls : IsClosed S := isClosed_eq (D.continuous.comp continuous_fst) continuous_snd
  have incl : (Submodule.span ℂ (tones H K) : Set ((ℝ →ᵇ Y) × (ℝ →ᵇ W))) ⊆ S := by
    intro p hp
    exact sub_eq_zero.mp (show D p.1 - p.2 = 0 from sub hp)
  exact fun _ hp => closure_minimal incl cls hp

/-- Construct an integrable inverse kernel by Fourier inversion. -/
theorem kernel (hk : IsCompact K)
    (sm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (gain : ∀ x ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ‖w‖ ≤ c*‖H x w‖) :
    ∃ F : ℝ → Y →L[ℂ] W, Continuous F ∧ Integrable F ∧
      ∀ a ∈ K, ∀ w, (𝓕 F a) (H a w) = w := by
  obtain ⟨f,hf,hc,left⟩ := Smooth.compact H hk sm gain
  let g := hc.toSchwartzMap hf
  let L := 𝓕⁻ g
  refine ⟨L,L.continuous,L.integrable,?_⟩
  intro a ha w
  rw [← SchwartzMap.fourier_coe]
  unfold L
  rw [fourier_fourierInv_eq]
  exact left a ha w

theorem decoder (hk : IsCompact K)
    (sm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (gain : ∀ x ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ‖w‖ ≤ c*‖H x w‖) :
    ∃ D : (ℝ →ᵇ Y) →L[ℂ] (ℝ →ᵇ W), ∀ p ∈ pairs H K, D p.1 = p.2 := by
  obtain ⟨F,cf,hf,h⟩ := kernel H K hk sm gain
  obtain ⟨D,_,eq⟩ := Convolver.operator F cf hf
  refine ⟨D,extend H K D ?_⟩
  intro a ha w
  ext1 t
  rw [eq,Convolver.harmonic F cf hf,h a ha w]
  rfl

theorem criterion (hk : IsCompact K)
    (sm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y) :
    (∃ D : (ℝ →ᵇ Y) →L[ℂ] (ℝ →ᵇ W), ∀ p ∈ pairs H K, D p.1 = p.2) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ K, ∀ w, ‖w‖ ≤ c*‖H a w‖ := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨‖D‖,norm_nonneg D,fun a ha w => ?_⟩
    have mem : (tone a (H a w),tone a w) ∈ pairs H K :=
      subset_closure (Submodule.subset_span (show _ ∈ tones H K from ⟨a,ha,w,rfl⟩))
    have e : D (tone a (H a w)) = tone a w := h _ mem
    have b := D.le_opNorm (tone a (H a w))
    rwa [e,pure_norm,pure_norm] at b
  rintro ⟨c,hc,g⟩
  exact decoder H K hk sm (fun x hx => ⟨c,hc,g x hx⟩)

#print axioms extend
#print axioms kernel
#print axioms decoder
#print axioms criterion
end
end Sampling.Transfer
