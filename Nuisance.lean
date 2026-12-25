import Progress
open Submodule Set
open scoped InnerProductSpace
namespace Sampling.Nuisance
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every lower bound on the distance after projection is exactly
a bound valid for every nuisance difference, even for a nonclosed range. -/
theorem eliminate (D : Submodule ℂ H) (y : H) (a : ℝ) :
    a ≤ ‖D.topologicalClosureᗮ.starProjection y‖ ↔ ∀ z : D, a ≤ ‖y - z.val‖ := by
  let L := D.topologicalClosure
  letI : CompleteSpace L := D.isClosed_topologicalClosure.completeSpace_coe
  constructor
  · intro h z
    have zero : Lᗮ.starProjection z.val = 0 := (Lᗮ.starProjection_apply_eq_zero_iff).mpr
      (L.le_orthogonal_orthogonal (D.le_topologicalClosure z.property))
    have e := Lᗮ.norm_starProjection_apply_le (y-z.val)
    rw [map_sub,zero,sub_zero] at e
    exact h.trans e
  · intro h
    have sub : closure (D : Set H) ⊆ {z : H | a ≤ ‖y-z‖} :=
      closure_minimal (fun z hz => h ⟨z,hz⟩)
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
    have p := L.starProjection_apply_mem y
    have main : a ≤ ‖y-L.starProjection y‖ := sub (by rwa [← D.topologicalClosure_coe])
    have e := starProjection_add_starProjection_orthogonal (K:=L) y
    rwa [← show y-L.starProjection y = Lᗮ.starProjection y from
      sub_eq_iff_eq_add'.mpr e.symm] 
#print axioms eliminate

/-- The set of permissible reciprocal Lipschitz constants is preserved
by eliminating the nuisance variables. -/
theorem decoder {X : Type*} [NormedAddCommGroup X] (W : Set X) (F : X → H)
    (D : Submodule ℂ H) {c : ℝ} (hc : 0 < c) :
    let M := fun p : W × D => F p.1.val + p.2.val
    (∀ x y : W, c*‖x.val-y.val‖ ≤ ‖D.topologicalClosureᗮ.starProjection (F x.val-F y.val)‖) ↔
    ∃ R : Set.range M → X, (∀ p, R ⟨M p,Set.mem_range_self _⟩ = p.1.val) ∧
      ∀ a b, dist (R a) (R b) ≤ c⁻¹ * dist a.val b.val := by
  intro M
  rw [← stable_on_image M (fun p => p.1.val)]
  constructor
  · rintro h ⟨x,u⟩ ⟨y,v⟩
    rw [dist_eq_norm,dist_eq_norm,le_inv_mul_iff₀ hc]
    change c*‖x.val-y.val‖ ≤ ‖F x.val+u.val-(F y.val+v.val)‖
    rw [show F x.val+u.val-(F y.val+v.val) = F x.val-F y.val-(v-u).val by
      simp only [Submodule.coe_sub];abel]
    exact (eliminate D _ _).mp (h x y) _
  · intro h x y
    apply (eliminate D _ _).mpr
    intro z
    have e := h (x,0) (y,z)
    rw [dist_eq_norm,dist_eq_norm,le_inv_mul_iff₀ hc] at e
    simpa [M,sub_add_eq_sub_sub] using e
#print axioms decoder

def sparse {I : Type*} (r : ℕ) (x : I → ℂ) := ∃ S : Finset I, S.card ≤ r ∧ ∀ i, i ∉ S → x i = 0

theorem differences {I : Type*} (r : ℕ) (x : I → ℂ) :
    sparse (2*r) x ↔ ∃ a b, sparse r a ∧ sparse r b ∧ x = a-b := by
  classical
  constructor
  · rintro ⟨S,small,supp⟩
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq (min_le_left S.card r)
    let a := fun i => if i ∈ U then x i else 0
    let b := fun i => if i ∈ U then 0 else -x i
    refine ⟨a,b,⟨U,by omega,fun i h => if_neg h⟩,⟨S \ U,?_,?_⟩,?_⟩
    · rw [Finset.card_sdiff_of_subset sub];omega
    · intro i hi
      by_cases u : i ∈ U
      · simp [b,u]
      · have h : i ∉ S := fun s => hi (Finset.mem_sdiff.mpr ⟨s,u⟩)
        simp [b,supp i h]
    · funext i
      by_cases h : i ∈ U <;> simp [a,b,h]
  · rintro ⟨a,b,⟨U,c,h⟩,⟨V,d,g⟩,rfl⟩
    refine ⟨U ∪ V,by have := Finset.card_union_le U V;omega,?_⟩
    intro i hi
    simp only [Finset.mem_union,not_or] at hi
    simp [h i hi.1,g i hi.2]
#print axioms differences

/-- Equality of the two sets of admissible lower singular bounds, hence
of their suprema. N can be any coefficient norm, in particular ℓ². -/
theorem column_bounds {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (r : ℕ) (F : (I → ℂ) →ₗ[ℂ] Y) (N : (I → ℂ) → ℝ) :
    {c : ℝ | ∀ x y, sparse r x → sparse r y → c*N (x-y) ≤ ‖F x-F y‖} =
    {c : ℝ | ∀ S : Finset I, S.card ≤ 2*r → ∀ z, (∀ i, i ∉ S → z i = 0) → c*N z ≤ ‖F z‖} := by
  ext c
  constructor
  · intro h S small z supp
    obtain ⟨x,y,hx,hy,rfl⟩ := (differences r z).mp ⟨S,small,supp⟩
    rw [map_sub]
    exact h x y hx hy
  · intro h x y hx hy
    obtain ⟨S,cS,s⟩ := (differences r (x-y)).mpr ⟨x,y,hx,hy,rfl⟩
    rw [← map_sub]
    exact h S cS _ s
#print axioms column_bounds
end
end Sampling.Nuisance
