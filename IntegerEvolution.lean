import Causal
import Bands

open Filter Set Topology Sampling.Causal Sampling.TailRecovery Sampling.Bands Sampling.Discrete
open scoped BoundedContinuousFunction ContDiff
namespace Sampling.IntegerEvolution
noncomputable section
variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)

def root (a : ℝ) := fourier 1 (a : UnitAddCircle)
def H (a : ℝ) := C.comp ((resolvent A (root a)).comp B)
variable {A}

omit [CompleteSpace X] in
theorem unit (ha : spectralRadius ℂ A < 1) (a : ℝ) :
    root a ∈ resolventSet ℂ A := by
  have e : ‖root a‖₊ = 1 := by ext; exact Circle.norm_coe _
  apply spectrum.mem_resolventSet_of_spectralRadius_lt
  rwa [e,ENNReal.coe_one]

omit [CompleteSpace W] [CompleteSpace Y] in
theorem smooth (ha : spectralRadius ℂ A < 1) (a : ℝ) :
    ContDiffAt ℝ ∞ (H A B C) a := by
  have z : ContDiff ℝ ∞ root := by
    unfold root
    simp_rw [fourier_coe_apply]
    have ofr : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul ofr).div_const _).cexp
  let M : ℝ → (X →L[ℂ] X) := fun t => root t • (1:X →L[ℂ] X) - A
  have m : ContDiff ℝ ∞ M := (z.smul contDiff_const).sub contDiff_const
  have u : IsUnit (M a) := unit ha a
  have inv : ContDiffAt ℝ ∞ Ring.inverse (M a) := contDiffAt_ringInverse ℝ u.unit
  let L := (ContinuousLinearMap.compL ℂ W X Y C).restrictScalars ℝ
  let F := ((ContinuousLinearMap.compL ℂ W X X).flip B).restrictScalars ℝ
  exact L.contDiff.contDiffAt.comp a (F.contDiff.contDiffAt.comp a
    (inv.comp a m.contDiffAt))

omit [CompleteSpace X] [CompleteSpace W] [CompleteSpace Y] in
theorem periodic (A : X →L[ℂ] X) (a : ℝ) : H A B C (a-1) = H A B C a := by
  have eq : ((↑(a-1) : UnitAddCircle)) = ↑a := by
    rw [AddCircle.coe_sub (1:ℝ),AddCircle.coe_period (1:ℝ),sub_zero]
  unfold H root
  rw [eq]

omit [CompleteSpace W] in
theorem harmonic (ha : spectralRadius ℂ A < 1) (a : ℝ) (w : W) (t : ℤ) :
    state A B (signal a w) t = fourier t (a:UnitAddCircle) •
      resolvent A (root a) (B w) := by
  let p := signal a w
  have e (j : ℤ) : state A B p (t+j) =
      fourier j (a:UnitAddCircle) • state A B p t := by
    unfold state
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro n
    unfold term
    rw [show t+j-1-(n:ℤ) = j+(t-1-n) by omega]
    change (A^n) (B (fourier (j+(t-1-(n:ℤ))) (a:UnitAddCircle) • w)) =
      _ • (A^n) (B (fourier (t-1-(n:ℤ)) (a:UnitAddCircle) • w))
    rw [fourier_add,mul_smul,map_smul,map_smul]
  let M := algebraMap ℂ (X →L[ℂ] X) (root a) - A
  have u : IsUnit M := unit ha a
  have h : M (state A B p t) = B (p t) := by
    change fourier 1 (a:UnitAddCircle) • state A B p t - A (state A B p t) = _
    rw [← e,step B ha,add_sub_cancel_left]
  have left : resolvent A (root a) * M = 1 := by
    rw [spectrum.resolvent_eq (unit ha a)]
    exact u.unit.inv_val
  have f := congrArg (fun x : X => resolvent A (root a) x) h
  dsimp only at f
  rw [← ContinuousLinearMap.mul_apply,left,ContinuousLinearMap.one_apply] at f
  rw [show signal a w = p from rfl,f]
  change resolvent A (root a) (B (fourier t (a:UnitAddCircle) • w)) = _
  rw [map_smul,map_smul]

/-- Bounded inputs may be extended arbitrarily to negative times.
Only nonnegative indices of the recursion are imposed. -/
def experiment (A : X →L[ℂ] X) (K : Set ℝ) (p : ℤ →ᵇ W) (y : ℤ →ᵇ Y) : Prop :=
  p ∈ band (integerTones K W) ∧ ∃ (u : ℤ →ᵇ W) (x : ℤ → X),
    (∀ n, 0 ≤ n → x (n+1) = A (x n)+B (u n)) ∧
    Tendsto (fun n => u n - p n) atTop (𝓝 0) ∧
    Tendsto (fun n => y n - C (x n)) atTop (𝓝 0)

omit [CompleteSpace W] [CompleteSpace Y] in
theorem identify (ha : spectralRadius ℂ A < 1) (K : Set ℝ)
    (R : (ℤ →ᵇ W) →L[ℂ] (ℤ →ᵇ Y)) (hr : ∀ p t, R p t = C (state A B p t)) :
    experiment B C A K = fits (integerTones K W) R := by
  funext p y
  apply propext
  constructor
  · rintro ⟨hp,u,x,step',hu,hy⟩
    have h := hy.add (Causal.limit B ha C R hr u p hu x step')
    exact ⟨hp,by simpa only [sub_add_sub_cancel,add_zero] using h⟩
  rintro ⟨hp,hy⟩
  refine ⟨hp,p,state A B p,fun n _ => step B ha p n,by simp,?_⟩
  simpa only [hr] using hy

/-- Lipschitz recovery on all attainable records and bounded linear recovery on
the space of profiles plus decaying errors have the very same frequency test. -/
theorem criterion (ha : spectralRadius ℂ A < 1) (K : Set ℝ)
    (hk : IsCompact K) (sub : K ⊆ Icc 0 1) :
    ((∃ c : ℝ, 0 ≤ c ∧ ∀ p q y z, experiment B C A K p y →
       experiment B C A K q z → dist p q ≤ c*dist y z) ↔ gain (H A B C) K) ∧
    ((∃ D : Projection.data ℤ Y →L[ℂ] (ℤ →ᵇ W), ∀ p y, experiment B C A K p y →
       ∃ h : y ∈ Projection.data ℤ Y, D ⟨y,h⟩ = p) ↔ gain (H A B C) K) := by
  obtain ⟨R,hr⟩ := Causal.operator B ha C
  rw [identify B C ha K R hr]
  refine Bands.discrete _ _ hk sub (fun a _ => periodic B C A a)
    (fun _ _ => Eventually.of_forall (smooth B C ha)) R ?_
  intro a _ w
  ext1 t
  rw [hr,harmonic B ha,map_smul]
  rfl

#print axioms unit
#print axioms smooth
#print axioms periodic
#print axioms harmonic
#print axioms identify
#print axioms criterion
end
end Sampling.IntegerEvolution

