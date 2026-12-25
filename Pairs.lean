import Consequences
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

open Set Module
open Sampling.Clocks
namespace Sampling.Pairs
noncomputable section

def branch (h : ℝ) (u : ℂ) (j : ℤ) : ℂ :=
  (Complex.log u + j * (2 * Real.pi * Complex.I)) / (h:ℂ)

theorem scalar (z : ℂ) (h : ℝ) : flow z h = Complex.exp ((h:ℂ)*z) := by
  rw [Complex.exp_eq_exp_ℂ,flow,smul_eq_mul]

theorem unwrap {u z : ℂ} {h : ℝ} (hh : h ≠ 0) (hu : u ≠ 0) :
    flow z h = u ↔ ∃ j : ℤ, z = branch h u j := by
  have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  rw [scalar, ← Complex.exp_log hu, Complex.exp_eq_exp_iff_exists_int, Complex.exp_log hu]
  apply exists_congr
  intro j
  rw [branch,eq_div_iff h0,mul_comm z]

theorem unwrap_unique {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    {z u v : ℂ} (e : flow z h = u) (f : flow z k = v) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      {w | ∃ j : ℤ, j.natAbs ≤ n ∧ w = branch h u j ∧ flow w k = v} = {z} := by
  have hu : u ≠ 0 := by rw [← e,scalar]; exact Complex.exp_ne_zero _
  obtain ⟨j,hj⟩ := (unwrap hh hu).mp e
  refine ⟨j.natAbs,fun n hn => Set.ext fun w => ?_⟩
  constructor
  · rintro ⟨l,_,hw,hv⟩
    exact two_exponentials irr (((unwrap hh hu).mpr ⟨l,hw⟩).trans e.symm) (hv.trans f.symm)
  · rintro rfl
    exact ⟨j,hn,hj,f⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def retained (U V : X →L[ℂ] X) (p : ℂ × ℂ) : Prop :=
  ∃ x : X, x ≠ 0 ∧ U x = p.1 • x ∧ V x = p.2 • x

theorem closed_pair (G : X →L[ℂ] X) (t : ℝ) (u : ℂ)
    (x : X) (e : flow G t x = u • x) : flow G t (G x) = u • G x := by
  have h : Commute G (flow G t) := ((Commute.refl G).smul_right (t:ℂ)).exp_right
  calc
    _ = G (flow G t x) := DFunLike.congr_fun h.eq.symm x
    _ = _ := by rw [e,map_smul]

variable [FiniteDimensional ℂ X]

theorem retained_finite (U V : X →L[ℂ] X) : Set.Finite {p | retained U V p} := by
  refine ((End.finite_hasEigenvalue U.toLinearMap).prod (End.finite_hasEigenvalue V.toLinearMap)).subset ?_
  rintro p ⟨x,hx,hu,hv⟩
  exact ⟨End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hu,hx⟩,
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hv,hx⟩⟩


/-- Take a generator eigenvector inside the common eigenspace. -/
theorem eigen_inside (G : X →L[ℂ] X) {h k : ℝ} {p : ℂ × ℂ}
    (r : retained (flow G h) (flow G k) p) :
    ∃ z : ℂ, ∃ x : X, x ≠ 0 ∧ G x = z • x ∧
      flow G h x = p.1 • x ∧ flow G k x = p.2 • x := by
  let S : Submodule ℂ X := End.eigenspace (flow G h).toLinearMap p.1 ⊓
    End.eigenspace (flow G k).toLinearMap p.2
  have mem (x : X) : x ∈ S ↔ flow G h x = p.1 • x ∧ flow G k x = p.2 • x :=
    and_congr End.mem_eigenspace_iff End.mem_eigenspace_iff
  obtain ⟨x,hx,h1,h2⟩ := r
  letI : Nontrivial S := ⟨⟨⟨x,(mem x).mpr ⟨h1,h2⟩⟩,0,
    fun e => hx (congrArg Subtype.val e)⟩⟩
  have inv : ∀ y ∈ S, G.toLinearMap y ∈ S := by
    intro y hy
    obtain ⟨a,b⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨closed_pair G h _ y a,closed_pair G k _ y b⟩
  obtain ⟨z,hz⟩ := End.exists_eigenvalue (G.toLinearMap.restrict inv)
  obtain ⟨y,hy⟩ := hz.exists_hasEigenvector
  exact ⟨z,y.val,fun e => hy.2 (Subtype.ext e),
    congrArg Subtype.val hy.apply_eq_smul, (mem y.val).mp y.property⟩


/-- Replace the algebraic right factor by an individual state vector. -/
theorem vector_recovery (G : X →L[ℂ] X) (x : X) (z : ℂ) {h k : ℝ}
    (irr : Irrational (h/k)) (hh : h ≠ 0) (n : ℕ) :
    let u := normalized z h (flow G h)
    let v := normalized z k (flow G k)
    ((u^(n+1)) x = 0 ∧ (v^(n+1)) x = 0 ↔ ((G - z • 1)^(n+1)) x = 0) ∧
    ((u^(n+1)) x = 0 → (v^(n+1)) x = 0 →
      G x = z • x + h⁻¹ • ((logPart n u) x)) := by
  dsimp only
  by_cases e : x = 0
  · simp [e]
  letI : CompleteSpace X := FiniteDimensional.complete ℂ X
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr e)
  let q : X →L[ℂ] X := g.smulRight x
  have hn : g x ≠ 0 := by rw [hg]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e)
  have iff0 (T : X →L[ℂ] X) : T * q = 0 ↔ T x = 0 := by
    constructor
    · intro ht
      have c : g x • T x = 0 := by
        rw [← map_smul]
        exact DFunLike.congr_fun ht x
      exact (smul_eq_zero.mp c).resolve_left hn
    intro hx
    ext y
    change T (g y • x) = 0
    rw [map_smul,hx,smul_zero]
  have res := primary_recovery G q z irr hh n
  dsimp only at res
  rw [Algebra.algebraMap_eq_smul_one,iff0,iff0,iff0] at res
  refine ⟨res.1, fun a b => ?_⟩
  have eq := DFunLike.congr_fun (res.2 a b) x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, q,ContinuousLinearMap.smulRight_apply, map_smul] at eq
  apply smul_right_injective _ hn
  dsimp only
  rw [smul_add,smul_comm (g x) z,smul_comm (g x) (h⁻¹)]
  exact eq

theorem eigen_flow (G : X →L[ℂ] X) {z : ℂ} {x : X} {h k : ℝ}
    (irr : Irrational (h/k)) (hh : h ≠ 0) (e : G x = z • x) :
    flow G h x = flow z h • x ∧ flow G k x = flow z k • x := by
  have test := (vector_recovery G x z irr hh 0).1.mpr (by simpa [sub_eq_zero] using e)
  have f (t : ℝ) (ht : (normalized z t (flow G t) ^ (0+1)) x = 0) :
      flow G t x = flow z t • x := by
    simp only [zero_add,pow_one,normalized,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,sub_eq_zero] at ht
    have l := congrArg (fun y : X => flow z t • y) ht
    dsimp only at l
    rw [smul_smul, ← law,add_neg_cancel,start,one_smul] at l
    exact l
  exact ⟨f h test.1,f k test.2⟩

theorem pairs_iff (G : X →L[ℂ] X) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    (p : ℂ × ℂ) :
    retained (flow G h) (flow G k) p ↔
      ∃ z : ℂ, End.HasEigenvalue G.toLinearMap z ∧ flow z h = p.1 ∧ flow z k = p.2 := by
  constructor
  · intro r
    obtain ⟨z,x,hx,e,u,v⟩ := eigen_inside G r
    obtain ⟨a,b⟩ := eigen_flow G irr hh e
    refine ⟨z, End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr e,hx⟩,
      smul_left_injective ℂ hx (a.symm.trans u), smul_left_injective ℂ hx (b.symm.trans v)⟩
  rintro ⟨z,hz,a,b⟩
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  obtain ⟨u,v⟩ := eigen_flow G irr hh (show G x = z • x from hx.apply_eq_smul)
  exact ⟨x,hx.2,by rw [u,a],by rw [v,b]⟩


def candidates (U V : X →L[ℂ] X) (h k : ℝ) (n : ℕ) : Set ℂ :=
  {z | ∃ p, retained U V p ∧ ∃ j : ℤ, j.natAbs ≤ n ∧ z = branch h p.1 j ∧ flow z k = p.2}

/-- For one finite search radius all retained pairs are resolved, with
the same exact answer for every larger radius. -/
theorem search (G : X →L[ℂ] X) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      candidates (flow G h) (flow G k) h k n = {z | End.HasEigenvalue G.toLinearMap z} := by
  classical
  let S := {p | retained (flow G h) (flow G k) p}
  have each (p : S) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      {z | ∃ j : ℤ, j.natAbs ≤ n ∧ z = branch h p.val.1 j ∧ flow z k = p.val.2} =
      {z | flow z h = p.val.1 ∧ flow z k = p.val.2} := by
    obtain ⟨w,_,a,b⟩ := (pairs_iff G irr hh p.val).mp p.property
    obtain ⟨N,s⟩ := unwrap_unique irr hh a b
    refine ⟨N, fun n hn => (s n hn).trans (Set.ext fun z => ?_)⟩
    constructor
    · rintro rfl
      exact ⟨a,b⟩
    rintro ⟨c,d⟩
    exact two_exponentials irr (c.trans a.symm) (d.trans b.symm)
  choose radius claim using each
  letI : Finite S := (retained_finite (flow G h) (flow G k)).to_subtype
  obtain ⟨N,hN⟩ := (Set.finite_range radius).bddAbove
  have good (n : ℕ) (hn : N ≤ n) (p : S) (z : ℂ) :
      (∃ j : ℤ, j.natAbs ≤ n ∧ z = branch h p.val.1 j ∧ flow z k = p.val.2) ↔
        flow z h = p.val.1 ∧ flow z k = p.val.2 :=
    Set.ext_iff.mp (claim p n ((hN (mem_range_self p)).trans hn)) z
  refine ⟨N, fun n hn => Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨p,hp,j,hj,u,v⟩
    obtain ⟨w,hw,a,b⟩ := (pairs_iff G irr hh p).mp hp
    obtain ⟨c,d⟩ := (good n hn ⟨p,hp⟩ z).mp ⟨j,hj,u,v⟩
    have e : z = w := two_exponentials irr (c.trans a.symm) (d.trans b.symm)
    exact e.symm ▸ hw
  intro hz
  let p := (flow z h, flow z k)
  have hp := (pairs_iff G irr hh p).mpr ⟨z,hz,rfl,rfl⟩
  exact ⟨p,hp,(good n hn ⟨p,hp⟩ z).mpr ⟨rfl,rfl⟩⟩


def both (U V : X →L[ℂ] X) (h k : ℝ) (m : ℕ) (z : ℂ) (x : X) : Prop :=
  ((normalized z h U)^m) x = 0 ∧ ((normalized z k V)^m) x = 0

def readColumn (U : X →L[ℂ] X) (h : ℝ) (m : ℕ) (z : ℂ) (x : X) :=
  z • x + h⁻¹ • ((logPart (m-1) (normalized z h U)) x)

theorem levels (G : X →L[ℂ] X) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    {m : ℕ} (hm : 0 < m) (z : ℂ) (x : X) :
    (both (flow G h) (flow G k) h k m z x ↔
      x ∈ End.genEigenspace G.toLinearMap z (m : ℕ∞)) ∧
    (both (flow G h) (flow G k) h k m z x → G x = readColumn (flow G h) h m z x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨eq,rule⟩ := vector_recovery G x z irr hh n
  refine ⟨eq.trans ?_, fun hx => rule hx.1 hx.2⟩
  rw [End.genEigenspace_nat,LinearMap.mem_ker,End.coe_pow,ContinuousLinearMap.coe_pow]
  rfl

theorem components (G : X →L[ℂ] X) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0)
    (x : X) :
    ∃ f : ℂ →₀ X, (∑ z ∈ f.support, f z) = x ∧
      ∀ z ∈ f.support, End.HasEigenvalue G.toLinearMap z ∧
        both (flow G h) (flow G k) h k (finrank ℂ X) z (f z) := by
  have top : x ∈ ⨆ z : ℂ, End.maxGenEigenspace G.toLinearMap z := by
    rw [End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,mem,s⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp top
  refine ⟨f,s,fun z hz => ?_⟩
  have hne := Finsupp.mem_support_iff.mp hz
  letI : Nontrivial X := ⟨⟨f z,0,hne⟩⟩
  have a := mem z
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at a
  exact ⟨End.hasEigenvalue_of_hasGenEigenvalue (End.hasGenEigenvalue_iff.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨f z,a,hne⟩)),
    (levels G irr hh finrank_pos z _).1.mpr a⟩

/-- The relation only refers to the two observed shifts, the clocks,
the search radius and the two vectors. -/
def assembled (U V : X →L[ℂ] X) (h k : ℝ) (n : ℕ) (x y : X) : Prop :=
  ∃ f : ℂ →₀ X, (∑ z ∈ f.support, f z) = x ∧
    (∀ z ∈ f.support, z ∈ candidates U V h k n ∧ both U V h k (finrank ℂ X) z (f z)) ∧
    (∑ z ∈ f.support, readColumn U h (finrank ℂ X) z (f z)) = y

theorem reconstruction (G : X →L[ℂ] X) {h k : ℝ} (irr : Irrational (h/k)) (hh : h ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y : X,
      assembled (flow G h) (flow G k) h k n x y ↔ G x = y := by
  obtain ⟨N,s⟩ := search G irr hh
  have result (f : ℂ →₀ X) (hF : ∀ z ∈ f.support,
      both (flow G h) (flow G k) h k (finrank ℂ X) z (f z)) :
      (∑ z ∈ f.support, readColumn (flow G h) h (finrank ℂ X) z (f z)) =
        G (∑ z ∈ f.support, f z) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z hz
    letI : Nontrivial X := ⟨⟨f z,0,Finsupp.mem_support_iff.mp hz⟩⟩
    exact ((levels G irr hh finrank_pos z (f z)).2 (hF z hz)).symm
  refine ⟨N, fun n hn x y => ?_⟩
  constructor
  · rintro ⟨f,hf,ok,eq⟩
    rw [result f (fun z hz => (ok z hz).2),hf] at eq
    exact eq
  intro hxy
  obtain ⟨f,hf,ok⟩ := components G irr hh x
  refine ⟨f,hf,fun z hz => ⟨?_,(ok z hz).2⟩,?_⟩
  · rw [s n hn]
    exact (ok z hz).1
  · rw [result f (fun z hz => (ok z hz).2),hf,hxy]

#print axioms scalar
#print axioms unwrap
#print axioms unwrap_unique
#print axioms closed_pair
#print axioms retained_finite
#print axioms eigen_inside
#print axioms vector_recovery
#print axioms eigen_flow
#print axioms pairs_iff
#print axioms search
#print axioms levels
#print axioms components
#print axioms reconstruction
end
end Sampling.Pairs

