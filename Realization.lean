import Pairs

open Sampling.Hankel Sampling.Clocks Module Filter
namespace Sampling.Realization
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem propagate {R : ℝ → (Y →L[ℂ] Y)}
    (startR : R 0 = 1) (lawR : ∀ t s, R (t+s) = R t * R s)
    (B : Y →L[ℂ] Y) (der : HasDerivAt R B 0) (t : ℝ) :
    R t = flow B t := by
  have diff (s : ℝ) : HasDerivAt R (B * R s) s := by
    have u : HasDerivAt (fun r : ℝ => R (r-s)) B s := by
      have d : HasDerivAt (fun r : ℝ => r-s) 1 s := (hasDerivAt_id' s).sub_const s
      have v : HasDerivAt R B (s-s) := by rwa [sub_self]
      simpa only [Function.comp_def,one_smul] using v.scomp (h := fun r => r-s) s d
    have m := u.mul_const (R s)
    exact m.congr_of_eventuallyEq (Eventually.of_forall fun r => by dsimp only; rw [← lawR,sub_add_cancel])
  let f := fun s => flow B (-s) * R s
  have zero (s : ℝ) : HasDerivAt f 0 s := by
    have neg : HasDerivAt (fun r : ℝ => flow B (-r)) (-(flow B (-s)*B)) s := by
      simpa only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul] using
        (derivative B (-s)).scomp s (hasDerivAt_id' s).neg
    have v := neg.mul (diff s)
    simpa only [neg_mul,mul_assoc,neg_add_cancel,f] using v
  have e := is_const_of_deriv_eq_zero (f:=f) (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  unfold f at e
  rw [neg_zero,start,startR,mul_one] at e
  have u := congrArg (fun z => flow B t * z) e
  simpa only [← mul_assoc,← law,add_neg_cancel,start,one_mul,mul_one] using u

theorem compressed (G : X →L[ℂ] X) (L : X →ₗ[ℂ] Y) (J : Y →ₗ[ℂ] X)
    (R : ℝ → Module.End ℂ Y) (idR : ∀ y, R 0 y = y)
    (lawR : ∀ t s y, R (t+s) y = R t (R s y))
    (fac : ∀ t y, R t y = L (flow G t (J y))) :
    ∃ B : Y →L[ℂ] Y, ∀ t y, R t y = flow B t y := by
  let D : (X →L[ℂ] X) →ₗ[ℂ] (Y →L[ℂ] Y) :=
    { toFun := fun A => LinearMap.toContinuousLinearMap (L.comp (A.toLinearMap.comp J))
      map_add' := by
        intro A A'
        ext y
        exact map_add L (A (J y)) (A' (J y))
      map_smul' := by
        intro c A
        ext y
        exact map_smul L c (A (J y)) }
  let U := fun t => D (flow G t)
  have eq (t y) : U t y = R t y := (fac t y).symm
  have idU : U 0 = 1 := by ext y; rw [eq,idR]; rfl
  have lawU (s t) : U (s+t) = U s * U t := by
    ext y
    rw [ContinuousLinearMap.mul_apply,eq,eq,eq,lawR]
  have dh : HasDerivAt U (D G) 0 := by
    have de := derivative G 0
    rw [start,one_mul] at de
    exact ((LinearMap.toContinuousLinearMap D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 de
  exact ⟨D G,fun t y => (eq t y).symm.trans (by rw [propagate idU lawU (D G) dh])⟩



def path (G : X →L[ℂ] X) (t : ℝ) : Module.End ℂ X := (flow G t).toLinearMap

omit [FiniteDimensional ℂ X] in
theorem group_start (G : X →L[ℂ] X) (x : X) : path G 0 x = x := by
  unfold path
  rw [start]
  rfl

theorem group_law (G : X →L[ℂ] X) (t s : ℝ) (x : X) :
    path G (t+s) x = path G t (path G s x) := by
  unfold path
  rw [law]
  rfl

theorem group_cont (G : X →L[ℂ] X) (x : X) :
    Continuous (fun t => path G t x) := by
  have ct : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (derivative G t).continuousAt)
  exact (ContinuousLinearMap.apply ℂ X x).continuous.comp ct

omit [FiniteDimensional ℂ Y] in
/-- The two shifted arrays are computed by the same exponential on
the range of the unshifted array, including when it has zero rank. -/
theorem hankel_generator (G : X →L[ℂ] X) (C : X →ₗ[ℂ] Y)
    {h k : ℝ} (irr : Irrational (h/k)) {r : ℕ} (hr : finrank ℂ X ≤ r) (x : X) :
    let M := matrix (path G) C h k r x
    let E := LinearMap.range (M 0)
    ∃ B : E →L[ℂ] E, ∀ t c,
      (flow B t ((M 0).rangeRestrict c) : Index r → Y) = M t c := by
  let M := matrix (path G) C h k r x
  let E := LinearMap.range (M 0)
  obtain ⟨R,eq,idR,lawR,_⟩ :=
    shifts (path G) C h k r x (group_start G) (group_law G) (group_cont G) irr hr
  obtain ⟨J,hJ⟩ := (M 0).rangeRestrict.exists_rightInverse_of_surjective
    (M 0).range_rangeRestrict
  obtain ⟨L,hL⟩ := E.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr E.subtype_injective)
  let P := (columns (path G) h k r x).comp J
  let Q := L.comp (observe (path G) C h k r)
  have fac (t : ℝ) (y : E) : R t y = Q (flow G t (P y)) := by
    have right : (M 0).rangeRestrict (J y) = y := DFunLike.congr_fun hJ y
    have left (z : E) : L z = z := DFunLike.congr_fun hL z
    change R t y = L (M t (J y))
    rw [← eq, right, left]
  obtain ⟨B,hB⟩ := compressed G Q P R idR lawR fac
  refine ⟨B,fun t c => ?_⟩
  rw [← hB]
  exact eq t c



def stack (w : ℕ → ℕ → Y) (r a b : ℕ) : (Index r → ℂ) →ₗ[ℂ] (Index r → Y) where
  toFun c i := ∑ j : Index r, c j •
    w (i.1.val + a + j.1.val) (i.2.val + b + j.2.val)
  map_add' := by intro c d; ext; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro z c; ext; simp [Finset.smul_sum,mul_smul]

def Matches (G : X →L[ℂ] X) (C : X →ₗ[ℂ] Y) (x : X) (h k : ℝ) (r : ℕ)
    (w : ℕ → ℕ → Y) :=
  ∀ n < 2*r, ∀ m < 2*r, w n m = C (flow G ((n:ℝ)*h + (m:ℝ)*k) x)

omit [FiniteDimensional ℂ Y] in
theorem stack_eq {G : X →L[ℂ] X} {C : X →ₗ[ℂ] Y} {x : X} {h k : ℝ}
    {r : ℕ} {w : ℕ → ℕ → Y} (hw : Matches G C x h k r w)
    {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    stack w r a b = matrix (path G) C h k r x ((a:ℝ)*h+(b:ℝ)*k) := by
  apply LinearMap.ext
  intro c
  funext i
  rw [entries (path G) C h k r x (group_law G)]
  change (∑ j : Index r, c j • w (i.1.val+a+j.1.val) (i.2.val+b+j.2.val)) = _
  apply Finset.sum_congr rfl
  intro j _
  have ni := i.1.isLt
  have nj := j.1.isLt
  have mi := i.2.isLt
  have mj := j.2.isLt
  change c j • w (i.1.val+a+j.1.val) (i.2.val+b+j.2.val) = _
  rw [hw _ (by omega) _ (by omega)]
  have e : ((↑(i.1.val+a+j.1.val):ℝ)*h + (↑(i.2.val+b+j.2.val):ℝ)*k) =
      time h k r i + (a*h+b*k) + time h k r j := by
    simp only [time,Nat.cast_add]
    ring
  rw [e]
  rfl

def Fits (M T : (Index r → ℂ) →ₗ[ℂ] (Index r → Y))
    (U : LinearMap.range M →L[ℂ] LinearMap.range M) : Prop :=
  ∀ c, (U (M.rangeRestrict c) : Index r → Y) = T c

omit [FiniteDimensional ℂ Y] in
theorem unique {r : ℕ} (M T : (Index r → ℂ) →ₗ[ℂ] (Index r → Y))
    (U V : LinearMap.range M →L[ℂ] LinearMap.range M) (f : Fits M T U) (g : Fits M T V) :
    U = V := by
  have surj : Function.Surjective M.rangeRestrict :=
    LinearMap.range_eq_top.mp M.range_rangeRestrict
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨c,rfl⟩ := surj y
  exact Subtype.ext ((f c).trans (g c).symm)

omit [FiniteDimensional ℂ Y] in
theorem raw_family {G : X →L[ℂ] X} {C : X →ₗ[ℂ] Y} {x : X} {h k : ℝ}
    {r : ℕ} {w : ℕ → ℕ → Y} (hw : Matches G C x h k r w)
    (irr : Irrational (h/k)) (hr : finrank ℂ X ≤ r) :
    let M := stack w r 0 0
    let E := LinearMap.range M
    ∃ B : E →L[ℂ] E, Fits M (stack w r 1 0) (flow B h) ∧
      Fits M (stack w r 0 1) (flow B k) ∧
      ∀ t c, (flow B t (M.rangeRestrict c) : Index r → Y) =
        matrix (path G) C h k r x t c := by
  have eq₀ : stack w r 0 0 = matrix (path G) C h k r x 0 := by
    simpa using stack_eq hw (a:=0) (b:=0) (by decide) (by decide)
  have eq₁ : stack w r 1 0 = matrix (path G) C h k r x h := by
    simpa using stack_eq hw (a:=1) (b:=0) (by decide) (by decide)
  have eq₂ : stack w r 0 1 = matrix (path G) C h k r x k := by
    simpa using stack_eq hw (a:=0) (b:=1) (by decide) (by decide)
  rw [eq₀,eq₁,eq₂]
  obtain ⟨B,b⟩ := hankel_generator G C irr hr x
  exact ⟨B,b h,b k,b⟩



def initial (M : (Index r → ℂ) →ₗ[ℂ] (Index r → Y)) (p : 0 < r) :
    LinearMap.range M :=
  M.rangeRestrict (fun i => if i = (⟨0,p⟩,⟨0,p⟩) then 1 else 0)

def readout (M : (Index r → ℂ) →ₗ[ℂ] (Index r → Y)) (p : 0 < r) :
    LinearMap.range M →ₗ[ℂ] Y :=
  (LinearMap.proj (R:=ℂ) (φ:=fun _ : Index r => Y) (⟨0,p⟩,⟨0,p⟩)).comp
    (LinearMap.range M).subtype

omit [FiniteDimensional ℂ Y] in
theorem same_record {G : X →L[ℂ] X} {C : X →ₗ[ℂ] Y} {x : X} {h k : ℝ}
    {r : ℕ} (p : 0 < r) {M : (Index r → ℂ) →ₗ[ℂ] (Index r → Y)}
    {B : LinearMap.range M →L[ℂ] LinearMap.range M}
    (idn : ∀ t c, (flow B t (M.rangeRestrict c) : Index r → Y) =
        matrix (path G) C h k r x t c) (t : ℝ) :
    readout M p (flow B t (initial M p)) = C (flow G t x) := by
  let i : Index r := (⟨0,p⟩,⟨0,p⟩)
  let e : Index r → ℂ := fun j => if j = i then 1 else 0
  change (flow B t (M.rangeRestrict e) : Index r → Y) i = _
  rw [idn,entries _ _ _ _ _ _ (group_law G)]
  simp [e,ite_smul,i,time,path]

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

omit [FiniteDimensional ℂ X] in
theorem as_real (G : X →L[ℂ] X) (t : ℝ) :
    flow G t = NormedSpace.exp (t • G) := by
  have e : (t:ℂ) • G = t • G := by
    ext y
    exact IsScalarTower.algebraMap_smul ℂ t (G y)
  rw [flow,e]

omit [FiniteDimensional ℂ Y] in
/-- Start with the measured rectangle. Recover the generator on the
range of its Hankel matrix, and the original visible polynomial. -/
theorem from_rectangle {G : X →L[ℂ] X} {C : X →ₗ[ℂ] Y} {x : X} {h k : ℝ}
    {r : ℕ} {w : ℕ → ℕ → Y} (hw : Matches G C x h k r w)
    (irr : Irrational (h/k)) (hh : h ≠ 0) (hr : finrank ℂ X ≤ r) (p : 0 < r) :
    let M := stack w r 0 0
    let E := LinearMap.range M
    ∃ (B : E →L[ℂ] E) (N : ℕ),
      Fits M (stack w r 1 0) (flow B h) ∧ Fits M (stack w r 0 1) (flow B k) ∧
      (∀ U V, Fits M (stack w r 1 0) U → Fits M (stack w r 0 1) V →
        ∀ n : ℕ, N ≤ n → ∀ a b : E, Pairs.assembled U V h k n a b ↔ B a = b) ∧
      (∀ t, readout M p (flow B t (initial M p)) = C (flow G t x)) ∧
      visiblePoly B.toLinearMap (readout M p) {initial M p} = visiblePoly G.toLinearMap C {x} := by
  let M := stack w r 0 0
  let E := LinearMap.range M
  obtain ⟨B,u,v,eq⟩ := raw_family hw irr hr
  obtain ⟨N,test⟩ := Pairs.reconstruction B irr hh
  have recd := same_record p eq
  refine ⟨B,N,u,v,?_,recd,?_⟩
  · intro U V hU hV
    rw [unique _ _ U _ hU u,unique _ _ V _ hV v]
    exact test
  let L : E →L[ℂ] Y := LinearMap.toContinuousLinearMap (readout M p)
  let D : X →L[ℂ] Y := LinearMap.toContinuousLinearMap C
  letI : CompleteSpace X := FiniteDimensional.complete ℂ X
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  apply (mixed_clocks B G L D (initial M p) x irr (le_max_left (finrank ℂ E) r)
    (hr.trans (le_max_right _ _)) ?_).2
  intro n _ m _
  rw [← as_real B,← as_real G]
  exact recd _

#print axioms propagate
#print axioms compressed
#print axioms group_start
#print axioms group_law
#print axioms group_cont
#print axioms hankel_generator
#print axioms stack_eq
#print axioms unique
#print axioms raw_family
#print axioms same_record
#print axioms as_real
#print axioms from_rectangle
end
end Sampling.Realization
