import Cycles
import Residues
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Topology ZMod
open scoped BoundedContinuousFunction
open Sampling.Harmonics Sampling.Filters Sampling.Residues Sampling.Cycles
namespace Sampling.Profile
noncomputable section

variable {N : ℕ} [NeZero N] {X W Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem bounded (u : ℕ → W) (p : ZMod N → W) (hu : tracks u p) :
    ∃ v : ℕ →ᵇ W, ∀ j, v j = u j := by
  have each (k : ZMod N) : ∃ R, ∀ m : ℕ, ‖u (m*N+k.val)‖ ≤ (R:ℝ) := by
    obtain ⟨R,hR⟩ := (hu k.val).norm.bddAbove_range
    exact ⟨R,fun m => hR (Set.mem_range_self m)⟩
  choose R hR using each
  obtain ⟨D,hD⟩ := (Set.finite_range R).bddAbove
  have b (j : ℕ) : ‖u j‖ ≤ D := by
    have q := (hR j (j/N)).trans (hD (Set.mem_range_self _))
    rwa [ZMod.val_natCast,Nat.mul_comm (j/N),Nat.div_add_mod] at q
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete u D b,fun _ => rfl⟩

abbrev Block (N : ℕ) (W : Type*) := PiLp 2 (fun _ : ZMod N => W)

variable (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)

def exactProfile (R : periodicData ℂ N Y →L[ℂ] Block N W) : Prop :=
  ∀ (u : ℕ → W) (p : ZMod N → W), tracks u p → ∀ x : ℕ → X,
    (∀ j, x (j+1) = A (x j)+B (u j)) →
    ∃ y : periodicData ℂ N Y, (∀ j, y.val j = C (x j)) ∧ R y = WithLp.toLp 2 p

theorem suffices_gain (ha : spectralRadius ℂ A < 1)
    {K : ℝ} (hk : 0 ≤ K) (g : gain N A B C K) :
    ∃ R : periodicData ℂ N Y →L[ℂ] Block N W, ‖R‖ ≤ K ∧ exactProfile A B C R := by
  obtain ⟨L,left,bd⟩ := inverses A B C hk g
  let T : periodicData ℂ N Y →ₗ[ℂ] Block N W :=
    (WithLp.linearEquiv 2 ℂ (ZMod N → W)).symm.toLinearMap.comp
      ((synthesis L).comp (extract N Y))
  have ht (y) : ‖T y‖ ≤ K*‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2]
    exact estimate L bd (extract N Y y) ‖y‖ (bound y)
  refine ⟨T.mkContinuous K ht,LinearMap.mkContinuous_norm_le T hk ht,?_⟩
  intro u p hu x step
  obtain ⟨v,hv⟩ := bounded u p hu
  have e : (v : ℕ → W) = u := funext hv
  subst u
  obtain ⟨y,z,hy,hz,hout⟩ := response ha B C v p hu x step
  refine ⟨y,hy,?_⟩
  change WithLp.toLp 2 (synthesis L (extract N Y y)) = _
  rw [hout,recover A B C ha L left z p hz]

def phase (k : ZMod N) (n : ℕ) := stdAddChar ((n:ZMod N)*k)
theorem phase_step (k : ZMod N) (n : ℕ) :
    phase k (n+1) = phase k n * stdAddChar k := by
  simp only [phase,Nat.cast_add,Nat.cast_one,add_mul,one_mul,AddChar.map_add_eq_mul]

omit [CompleteSpace W] in
theorem mode_norm (k : ZMod N) (w : W) :
    ‖(WithLp.toLp 2 (fun j : ZMod N => stdAddChar (j*k) • w) : Block N W)‖ =
      Real.sqrt (N:ℝ) * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  change ∑ j : ZMod N, ‖stdAddChar (j*k) • w‖^2 = _
  simp [norm_smul,ZMod.card]

omit [CompleteSpace X] [CompleteSpace W] [CompleteSpace Y] in
theorem necessary_gain (ha : spectralRadius ℂ A < 1)
    {K : ℝ} (hk : 0 ≤ K) (R : periodicData ℂ N Y →L[ℂ] Block N W)
    (le : ‖R‖ ≤ K) (ok : exactProfile A B C R) : gain N A B C K := by
  intro k w
  let z := resolvent A (stdAddChar k) (B w)
  have ze : stdAddChar k • z = A z+B w := (solved A ha k _ _).mpr rfl
  let x := fun n : ℕ => phase k n • z
  let u := fun n : ℕ => phase k n • w
  let p := fun j : ZMod N => stdAddChar (j*k) • w
  have ht : tracks u p := by
    intro r
    have e (m : ℕ) : u (m*N+r) = p r := by simp [u,p,phase]
    simp_rw [e]
    exact tendsto_const_nhds
  have step (n : ℕ) : x (n+1) = A (x n) + B (u n) := by
    simp only [x,u,phase_step,mul_smul,ze,smul_add,map_smul]
  obtain ⟨y,hy,he⟩ := ok u p ht x step
  have b : ‖y‖ ≤ ‖C z‖ := by
    change ‖y.val‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro j
    rw [hy]
    simp [x,phase,map_smul,norm_smul]
  have l := (R.le_opNorm y).trans (mul_le_mul le b (norm_nonneg _) hk)
  rw [he,mode_norm] at l
  exact l

/-- Exact operator-norm threshold on the whole residue-convergent record
space, including arbitrary initial states and vanishing input errors. -/
theorem sharp (ha : spectralRadius ℂ A < 1) {K : ℝ} (hk : 0 ≤ K) :
    (∃ R : periodicData ℂ N Y →L[ℂ] Block N W, ‖R‖ ≤ K ∧ exactProfile A B C R) ↔
      ∀ k : ZMod N, ∀ w : W, Real.sqrt (N:ℝ)*‖w‖ ≤ K*‖transfer A B C k w‖ := by
  exact ⟨fun ⟨R,h,e⟩ => necessary_gain A B C ha hk R h e,suffices_gain A B C ha hk⟩

#print axioms bounded
#print axioms suffices_gain
#print axioms phase_step
#print axioms mode_norm
#print axioms necessary_gain
#print axioms sharp
end
end Sampling.Profile
