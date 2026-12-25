import Progress

open Filter Topology
open scoped BoundedContinuousFunction
open Sampling.Filters
namespace Sampling.Residues
noncomputable section

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def tracks (u : ℕ → E) (p : ZMod N → E) : Prop :=
  ∀ r : ℕ, Tendsto (fun m : ℕ => u (m*N+r)) atTop (𝓝 (p r))

omit [NormedSpace ℂ E] in
theorem unique {u : ℕ → E} {p q : ZMod N → E} (a : tracks u p) (b : tracks u q) : p = q := by
  ext1 k
  simpa using tendsto_nhds_unique (a k.val) (b k.val)

def limit (u : ℕ → E) (h : HasProfile N u) (k : ZMod N) := (h k.val).choose

omit [NormedSpace ℂ E] [NeZero N] in
theorem converges (u : ℕ → E) (h : HasProfile N u) : tracks u (limit u h) := by
  intro r
  have ht : Tendsto (fun m : ℕ => m+r/N) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m (r/N)) tendsto_id
  apply (((h (r : ZMod N).val).choose_spec).comp ht).congr'
  filter_upwards with m
  simp only [Function.comp_apply,Nat.add_mul,ZMod.val_natCast,Nat.add_assoc,
    Nat.mul_comm (r/N) N,Nat.div_add_mod]

def extract (N : ℕ) [NeZero N] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    periodicData ℂ N E →ₗ[ℂ] (ZMod N → E) where
  toFun u := limit u.val u.property
  map_add' u v := by
    apply unique (converges (u+v).val (u+v).property)
    intro r
    exact ((converges u.val u.property) r).add ((converges v.val v.property) r)
  map_smul' c u := by
    apply unique (converges (c • u).val (c • u).property)
    intro r
    exact ((converges u.val u.property) r).const_smul c

theorem bound (u : periodicData ℂ N E) (k : ZMod N) :
    ‖extract N E u k‖ ≤ ‖u‖ := by
  have p : HasProfile N u.val := u.property
  apply le_of_tendsto (p k.val).choose_spec.norm
  filter_upwards with m
  exact u.val.norm_coe_le_norm _

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem response {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (u : ℕ →ᵇ W) (p : ZMod N → W) (hu : tracks u p) (x : ℕ → X)
    (step : ∀ j, x (j+1) = A (x j) + B (u j)) :
    ∃ (y : periodicData ℂ N Y) (z : ZMod N → X),
      (∀ j, y.val j = C (x j)) ∧ (∀ j, z (j+1) = A (z j)+B (p j)) ∧
      extract N Y y = fun j => C (z j) := by
  have hp : HasProfile N u := fun r => ⟨_,hu r⟩
  have hx := state_profile ha B (NeZero.pos N) x u hp step
  obtain ⟨y,hy⟩ := observation_record ha B C (NeZero.pos N) x u hp step
  let z : ZMod N → X := limit x hx
  have ht : tracks x z := converges x hx
  refine ⟨y,z,hy,?_,?_⟩
  · intro k
    have a := ht (k.val+1)
    have b := ((A.continuous.tendsto _).comp (ht k.val)).add ((B.continuous.tendsto _).comp (hu k.val))
    simp only [← Nat.add_assoc,step,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at a
    simpa only [Function.comp_def,ZMod.natCast_zmod_val] using tendsto_nhds_unique a b
  apply unique (converges y.val y.property)
  intro r
  simpa only [hy,Function.comp_def] using (C.continuous.tendsto _).comp (ht r)

#print axioms unique
#print axioms converges
#print axioms bound
#print axioms response
end
end Sampling.Residues
