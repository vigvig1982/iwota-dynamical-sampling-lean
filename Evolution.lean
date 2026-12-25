import Flow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

open Set Filter Topology MeasureTheory Sampling.HalfLine Sampling.Convolver
open scoped BoundedContinuousFunction ContDiff
namespace Sampling.Generator
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (F : Flow X)

def freq (a : ℝ) := (↑(2 * Real.pi * a) : ℂ) * Complex.I

theorem wave_zero (a : ℝ) : wave a 0 = 1 := by simp [wave]

theorem derivative (a : ℝ) : HasDerivAt (wave a) (freq a) 0 := by
  have e : wave a = fun t : ℝ => Complex.exp ((t:ℂ)*freq a) := by
    funext t
    unfold wave freq
    congr 1
    push_cast
    ring
  rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const (freq a)).cexp

/- Construct the bounded inverse candidate directly from the strong integral. -/
omit [CompleteSpace X] in
theorem build (a : ℝ) : ∃ R : X →L[ℂ] X, ∀ x, R x = run F (tone a x) 0 := by
  obtain ⟨L,h⟩ := HalfLine.operator F
  let A : X →ₗ[ℂ] X := {
    toFun x := L (tone a x) 0
    map_add' := by
      intro x y
      have e : tone a (x+y) = tone a x + tone a y := by
        ext1 t
        exact smul_add (wave a t) x y
      rw [e,map_add]
      rfl
    map_smul' := by
      intro c x
      have e : tone a (c • x) = c • tone a x := by
        ext1 t
        exact smul_comm (wave a t) c x
      rw [e,map_smul]
      rfl }
  refine ⟨A.mkContinuous ‖L‖ (fun x => ?_),fun x => h _ _⟩
  exact ((L (tone a x)).norm_coe_le_norm 0).trans
    ((L.le_opNorm _).trans (by rw [pure_norm]))

def R (a : ℝ) := (build F a).choose

omit [CompleteSpace X] in
theorem formula (a : ℝ) (x : X) : R F a x = run F (tone a x) 0 :=
  (build F a).choose_spec x

omit [CompleteSpace X] in
theorem harmonic (a t : ℝ) (x : X) :
    run F (tone a x) t = wave a t • R F a x := by
  rw [formula]
  unfold run
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with s
  change F.T s (wave a (t-s) • x) = wave a t • F.T s (wave a (0-s) • x)
  rw [show t-s = t+(0-s) by ring,Bands.wave_add,mul_smul,map_smul]

theorem commute (a : ℝ) (h : ℝ) (hh : 0 ≤ h) (x : X) :
    R F a (F.T h x) = F.T h (R F a x) := by
  rw [formula,formula]
  unfold run
  rw [← (F.T h).integral_comp_comm (HalfLine.integrable F _ _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  have s0 : 0 ≤ s := le_of_lt hs
  change F.T s (wave a (0-s) • F.T h x) = F.T h (F.T s (wave a (0-s) • x))
  rw [map_smul,map_smul,map_smul,← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply,← F.law _ _ s0 hh,← F.law _ _ hh s0,add_comm s h]

def integrand (a : ℝ) (x : X) (s : ℝ) := wave a (0-s) • posTime F s x

theorem difference (a : ℝ) (x : X) (h : ℝ) (hh : 0 ≤ h) :
    F.T h (R F a x) = wave a h •
      (R F a x - ∫ s in (0:ℝ)..h, integrand F a x s) := by
  have b := Split.split F (tone a x) hh
  rw [harmonic,← formula] at b
  have c : (∫ s in (0:ℝ)..h, F.T s (tone a x (h-s))) =
      wave a h • ∫ s in (0:ℝ)..h, integrand F a x s := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hh] at hs
    change F.T s (wave a (h-s) • x) = wave a h • (wave a (0-s) • F.T (max s 0) x)
    rw [max_eq_left hs.1,show h-s = h+(0-s) by ring,Bands.wave_add,
      mul_smul,map_smul,map_smul]
  rw [smul_sub,b,c,add_sub_cancel_left]

/-- Graph of the possibly unbounded generator, using its right derivative. -/
def domain (x v : X) := HasDerivWithinAt (fun h => F.T h x) v (Ici 0) 0

theorem solves (a : ℝ) (x : X) :
    domain F (R F a x) (freq a • R F a x - x) := by
  have c : Continuous (integrand F a x) := by
    have ca : Continuous (wave a) := by unfold wave; fun_prop
    exact (ca.comp (continuous_const.sub continuous_id)).smul (strong F x)
  have b : integrand F a x 0 = x := by
    simp [integrand,posTime,F.start,wave_zero]
  have d := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (0:ℝ) 0) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  rw [b] at d
  have e := (derivative a).smul (d.const_sub (R F a x))
  simp only [wave_zero,one_smul,intervalIntegral.integral_same,sub_zero,
    neg_add_eq_sub] at e
  exact e.hasDerivWithinAt.congr (fun h hh => difference F a x h hh) (difference F a x 0 le_rfl)

theorem inverse (a : ℝ) (x v : X) (h : domain F x v) :
    R F a (freq a • x - v) = x := by
  have hd : HasDerivWithinAt (fun s => (R F a).restrictScalars ℝ (F.T s x))
      (R F a v) (Ici 0) 0 := by
    have d := (hasDerivWithinAt_const (0:ℝ) (Ici 0) ((R F a).restrictScalars ℝ)).clm_apply
      (show HasDerivWithinAt _ _ _ _ from h)
    simpa only [ContinuousLinearMap.zero_apply,zero_add] using d
  have b : domain F (R F a x) (R F a v) :=
    hd.congr (fun s hs => (commute F a s hs x).symm) (commute F a 0 le_rfl x).symm
  have eq := (b.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((solves F a x).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [map_sub,map_smul,eq,sub_sub_cancel]

theorem resolvent (a : ℝ) (x y : X) :
    domain F x (freq a • x - y) ↔ x = R F a y := by
  constructor
  · intro h
    have e := inverse F a x _ h
    rw [sub_sub_cancel] at e
    exact e.symm
  rintro rfl
  exact solves F a y

theorem identity (a b : ℝ) : (1 + (freq b-freq a) • R F a) * R F b = R F a := by
  ext x
  have h := inverse F a _ _ (solves F b x)
  rw [map_sub,map_smul,map_sub,map_smul] at h
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,sub_smul]
  exact (show R F b x + (freq b • R F a (R F b x) - freq a • R F a (R F b x)) =
    R F a x by
      conv => lhs; lhs; rw [← h]
      abel)

theorem smooth (a : ℝ) : ContDiffAt ℝ ∞ (R F) a := by
  let N := fun s => (1:X →L[ℂ] X) + (freq s - freq a) • R F a
  have c : ContDiff ℝ ∞ freq := by
    unfold freq
    push_cast
    have ofr : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul ofr).mul contDiff_const
  have d : ContDiff ℝ ∞ N :=
    contDiff_const.add ((c.sub contDiff_const).smul contDiff_const)
  have hu : IsUnit (N a) := by simp [N]
  have inv : ContDiffAt ℝ ∞ Ring.inverse (N a) := contDiffAt_ringInverse ℝ hu.unit
  have loc : ContDiffAt ℝ ∞ (fun s => Ring.inverse (N s) * R F a) a :=
    (inv.comp a d.contDiffAt).mul contDiffAt_const
  apply loc.congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.eventually (Units.isOpen.eventually_mem hu)] with b hb
  have e : N b * R F b = R F a := identity F a b
  rw [← e,← mul_assoc,Ring.inverse_mul_cancel _ hb,one_mul]

#print axioms wave_zero
#print axioms derivative
#print axioms build
#print axioms formula
#print axioms harmonic
#print axioms commute
#print axioms difference
#print axioms solves
#print axioms inverse
#print axioms resolvent
#print axioms identity
#print axioms smooth
end
end Sampling.Generator


open Filter Set Topology MeasureTheory Sampling.HalfLine Sampling.TailRecovery
  Sampling.Bands Sampling.Convolver
open scoped BoundedContinuousFunction ContDiff
namespace Sampling.RealEvolution
noncomputable section

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (F : Flow X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)

def H (a : ℝ) := C.comp ((Generator.R F a).comp B)

omit [CompleteSpace W] [CompleteSpace Y] in
theorem smooth (a : ℝ) : ContDiffAt ℝ ∞ (H F B C) a := by
  let L := (ContinuousLinearMap.compL ℂ W X Y C).restrictScalars ℝ
  let P := ((ContinuousLinearMap.compL ℂ W X X).flip B).restrictScalars ℝ
  exact L.contDiff.contDiffAt.comp a (P.contDiff.contDiffAt.comp a (Generator.smooth F a))

def mild (u : ℝ →ᵇ W) (x : X) (t : ℝ) :=
  F.T t x + ∫ s in (0:ℝ)..t, F.T s (B (u (t-s)))

def experiment (K : Set ℝ) (p : ℝ →ᵇ W) (y : ℝ →ᵇ Y) : Prop :=
  p ∈ band (realTones K W) ∧ ∃ (u : ℝ →ᵇ W) (x : X),
    Tendsto (fun t => u t - p t) atTop (𝓝 0) ∧
    Tendsto (fun t => y t - C (mild F B u x t)) atTop (𝓝 0)

variable (L : (ℝ →ᵇ W) →L[ℂ] (ℝ →ᵇ X)) (S : (ℝ →ᵇ X) →L[ℂ] (ℝ →ᵇ X))
    (O : (ℝ →ᵇ X) →L[ℂ] (ℝ →ᵇ Y))

omit [CompleteSpace W] in
theorem limit (hL : ∀ p t, L p t = B (p t)) (hS : ∀ p t, S p t = run F p t)
    (u p : ℝ →ᵇ W) (hu : Tendsto (fun t => u t - p t) atTop (𝓝 0)) (x : X) :
    Tendsto (fun t => mild F B u x t - S (L p) t) atTop (𝓝 0) := by
  have a := Split.initial F (x - run F (L u) 0)
  have hv : Tendsto (fun t => L (u-p) t) atTop (𝓝 0) := by
    simpa only [hL,BoundedContinuousFunction.sub_apply,Function.comp_apply,
      map_zero,Function.comp_def] using (B.continuous.tendsto _).comp hu
  have b := Split.vanishing F (p:=L (u-p)) hv
  have lim := a.add b
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← hS (L (u-p)) t,map_sub L,map_sub S,BoundedContinuousFunction.sub_apply,
    hS (L u) t,Split.split F _ ht,map_sub]
  unfold mild
  simp only [hL]
  abel

omit [CompleteSpace W] [CompleteSpace Y] in
theorem identify (hL : ∀ p t, L p t = B (p t)) (hS : ∀ p t, S p t = run F p t)
    (hO : ∀ p t, O p t = C (p t)) (K : Set ℝ) :
    experiment F B C K = fits (realTones K W) (O.comp (S.comp L)) := by
  funext p y
  apply propext
  constructor
  · rintro ⟨hp,u,x,hu,hy⟩
    have b := (C.continuous.tendsto _).comp (limit F B L S hL hS u p hu x)
    rw [map_zero] at b
    refine ⟨hp,?_⟩
    simpa only [ContinuousLinearMap.comp_apply,hO,Function.comp_def,map_sub,
      sub_add_sub_cancel,add_zero] using hy.add b
  rintro ⟨hp,hy⟩
  refine ⟨hp,p,run F (L p) 0,by simp,?_⟩
  apply hy.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hO,hS,Split.split F _ ht]
  unfold mild
  simp only [hL]
  rw [add_comm]

omit [CompleteSpace X] [CompleteSpace W] [CompleteSpace Y] in
theorem harmonic (hL : ∀ p t, L p t = B (p t)) (hS : ∀ p t, S p t = run F p t)
    (hO : ∀ p t, O p t = C (p t)) (a : ℝ) (w : W) :
    O (S (L (tone a w))) = tone a (H F B C a w) := by
  have m : L (tone a w) = tone a (B w) := by
    ext1 t
    rw [hL]
    exact B.map_smul (wave a t) w
  ext1 t
  rw [hO,hS,m,Generator.harmonic,map_smul]
  rfl

/-- Start with the strongly continuous semigroup, the exponential bound,
the input operator, the sensor and the compact frequency set. -/
theorem criterion (K : Set ℝ) (hk : IsCompact K) :
    ((∃ c : ℝ, 0 ≤ c ∧ ∀ p q y z, experiment F B C K p y →
       experiment F B C K q z → dist p q ≤ c*dist y z) ↔ gain (H F B C) K) ∧
    ((∃ D : Projection.data ℝ Y →L[ℂ] (ℝ →ᵇ W), ∀ p y, experiment F B C K p y →
       ∃ h : y ∈ Projection.data ℝ Y, D ⟨y,h⟩ = p) ↔ gain (H F B C) K) := by
  obtain ⟨L,hL⟩ := Split.act B
  obtain ⟨S,hS⟩ := HalfLine.operator F
  obtain ⟨O,hO⟩ := Split.act C
  rw [identify F B C L S O hL hS hO K]
  exact Bands.continuous _ _ hk (fun _ _ => Eventually.of_forall (smooth F B C))
    (O.comp (S.comp L)) (fun a _ => harmonic F B C L S O hL hS hO a)

#print axioms smooth
#print axioms limit
#print axioms identify
#print axioms harmonic
#print axioms criterion
end
end Sampling.RealEvolution

