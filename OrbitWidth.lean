import FrameExtensions

/-! Corollary 3.6. We use s = -log |λ|, so the weight is compared to
1 - exp (-(2*s)). The factor p includes the oscillatory phase, in the
coordinate convention ⟪v(t), e_i⟫. No condition on that phase is needed. -/
open Set
open scoped InnerProductSpace lp ComplexConjugate
open Sampling.Columns Sampling.Fixed Sampling.Radial
namespace Sampling.Orbit
noncomputable section

def Weights (s : ℕ → ℝ) (g : ℕ → ℂ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ i,
    l * (1 - Real.exp (-(2*s i))) ≤ ‖g i‖^2 ∧
    ‖g i‖^2 ≤ u * (1 - Real.exp (-(2*s i)))

theorem ratios {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (anti : Antitone s)
    {g : ℕ → ℂ} (hg : Weights s g) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ i,
      L ≤ ‖g i / (Real.sqrt (s i) : ℂ)‖ ∧ ‖g i / (Real.sqrt (s i) : ℂ)‖ ≤ U := by
  obtain ⟨l,u,hl,hu,b⟩ := hg
  have hp := Real.exp_pos (-(2*s 0))
  refine ⟨Real.sqrt (l*(2*Real.exp (-(2*s 0)))), Real.sqrt (u*2),
    Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro i
  have hi := hs i
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*s i))
    (Real.exp_pos (-(2*s i))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have he : Real.exp (-(2*s 0)) ≤ Real.exp (-(2*s i)) :=
    Real.exp_le_exp.mpr (by linarith [anti (Nat.zero_le i)])
  have low : 2*Real.exp (-(2*s 0))*s i ≤ 1 - Real.exp (-(2*s i)) := by
    nlinarith [mul_le_mul_of_nonneg_right he hi.le]
  have high : 1 - Real.exp (-(2*s i)) ≤ 2*s i := by
    linarith [Real.add_one_le_exp (-(2*s i))]
  have eq : ‖g i / (Real.sqrt (s i) : ℂ)‖^2 = ‖g i‖^2 / s i := by
    rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hi.le]
  rw [Real.sqrt_le_iff,Real.le_sqrt (norm_nonneg _) (by positivity),eq,
    le_div_iff₀ hi,div_le_iff₀ hi,mul_assoc,mul_assoc u]
  exact ⟨⟨norm_nonneg _, (mul_le_mul_of_nonneg_left low hl.le).trans (b i).1⟩,
    (b i).2.trans (mul_le_mul_of_nonneg_left high hu.le)⟩
#print axioms ratios

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Build the normalized rows in H from the measured rows. -/
theorem normalize (e : ℕ → H) (o : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (range e) : Set H)) (v : I → H)
    (q : ℕ → I → ℂ) (r : ℕ → ℂ) {L : ℝ} (hl : 0 < L)
    (lb : ∀ i, L ≤ ‖r i‖) (rel : ∀ i z, ⟪v z,e i⟫_ℂ = r i * q i z) :
    ∃ w : I → H, ∀ i z, ⟪w z,e i⟫_ℂ = q i z := by
  let B := HilbertBasis.mk o (ge_of_eq (Submodule.dense_iff_topologicalClosure_eq_top.mp hd))
  have hB : ⇑B = e := HilbertBasis.coe_mk _ _
  have mem (z : I) : Memℓp (fun i => conj (q i z)) 2 := by
    have h : Summable fun i => ‖q i z‖^2 := by
      refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_
        ((o.inner_products_summable (v z)).mul_left (L^2)⁻¹)
      intro i
      rw [norm_inner_symm, rel, norm_mul, mul_pow,le_inv_mul_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (lb i) 2) (sq_nonneg _)
    apply memℓp_gen
    simpa only [Complex.norm_conj,ENNReal.toReal_ofNat,Real.rpow_ofNat] using h
  let f : I → ℓ²(ℕ,ℂ) := fun z => ⟨_,mem z⟩
  refine ⟨fun z => B.repr.symm (f z),?_⟩
  intro i z
  rw [← hB, ← inner_conj_symm, ← HilbertBasis.repr_apply_apply, B.repr.apply_symm_apply]
  exact starRingEnd_self_apply (q i z)
#print axioms normalize

def Test (e : ℕ → H) (t : I → ℝ) (s : ℕ → ℝ) (m : ℕ) (w : I → H) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ budget t s D ∧
    ∃ (N : ℕ) (a : ℝ), 0 < N ∧ Blocks.moment (envelope m D) < (N:ℝ)*a ∧
      ∀ k (S : Finset ℕ) (c : ℕ → ℂ), S ⊆ Finset.Ico k (k+N) →
        a * mass S c ≤ ∑' z, ‖⟪w z,mix e S c⟫_ℂ‖^2

theorem width [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] (e : ℕ → H) (o : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (range e) : Set H))
    (v : I → H) (t : I → ℝ) (ht : ∀ z, 0 ≤ t z) (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (anti : Antitone s) {m : ℕ} (hm : 0 < m) (step : ∀ i, 2*s (i+m) ≤ s i)
    (g : ℕ → ℂ) (hg : Weights s g) (p : ℕ → I → ℂ)
    (hp : ∀ i z, ‖p i z‖ = Real.exp (-(s i)*t z))
    (hv : ∀ i z, ⟪v z,e i⟫_ℂ = g i * p i z) :
    SumFrame (fun z x => ‖⟪v z,x⟫_ℂ‖^2) ↔
      ∃ w : I → H, (∀ i z, ⟪w z,e i⟫_ℂ = (Real.sqrt (s i) : ℂ) * p i z) ∧
        Test e t s m w := by
  let r := fun i => g i / (Real.sqrt (s i) : ℂ)
  let q := fun i z => (Real.sqrt (s i) : ℂ) * p i z
  obtain ⟨L,U,hL,hU,hb⟩ := ratios hs anti hg
  have rel (i z) : ⟪v z,e i⟫_ℂ = r i * q i z := by
    have nz : (Real.sqrt (s i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hs i)).ne'
    unfold r q
    rw [hv,← mul_assoc,div_mul_cancel₀ _ nz]
  have link (w : I → H) (hw : ∀ i z, ⟪w z,e i⟫_ℂ = q i z) :
      SumFrame (fun z x => ‖⟪v z,x⟫_ℂ‖^2) ↔ Test e t s m w := by
    refine (Sampling.Weights.diagonal_iff e o hd w v r hL hU hb
      (fun i z => by rw [hw,rel])).trans (width_iff e o hd w t ht s hs anti hm step ?_)
    intro i z
    rw [hw]
    unfold q
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hp]
  constructor
  · intro frame
    obtain ⟨w,hw⟩ := normalize e o hd v q r hL (fun i => (hb i).1) rel
    exact ⟨w,hw,(link w hw).mp frame⟩
  · rintro ⟨w,hw,d⟩
    exact (link w hw).mpr d
#print axioms width

/-- For one zero eigenvalue, Λ is the full set of times and NZ Λ
is the set on which that coordinate contributes zero. -/
def NZ (Λ : Set ℝ) : Set Λ := {t | t.val ≠ 0}

def row (v : ℝ → H) (b : ℂ) (x : H) (z : ℂ) (t : ℝ) : ℝ :=
  ‖⟪v t,x⟫_ℂ + (if t = 0 then conj b * z else 0)‖^2

def Full (Λ : Set ℝ) (v : ℝ → H) (b : ℂ) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ (x : H) (z : ℂ),
    Summable (fun t : Λ => row v b x z t) ∧
    a * (‖x‖^2 + ‖z‖^2) ≤ ∑' t : Λ, row v b x z t ∧
    (∑' t : Λ, row v b x z t) ≤ B * (‖x‖^2 + ‖z‖^2)

open scoped Classical in
omit [CompleteSpace H] in
theorem split (Λ : Set ℝ) (v : ℝ → H) (b : ℂ) :
    Full Λ v b ↔ ZeroMode.joined (fun t : NZ Λ => v t.val)
      (if 0 ∈ Λ then innerSL ℂ (v 0) else 0) (if 0 ∈ Λ then conj b else 0) := by
  unfold Full ZeroMode.joined
  refine exists_congr fun a => exists_congr fun B => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun x => forall_congr' fun z => ?_
  let f := fun t : Λ => row v b x z t
  have nz : (fun t : NZ Λ => f t.val) = (fun t : NZ Λ => ‖⟪v t.val,x⟫_ℂ‖^2) := by
    funext t
    have ht : t.val.val ≠ 0 := t.property
    simp [f,row,ht]
  let C := (NZ Λ)ᶜ
  have hz (t : C) : t.val.val = 0 := not_not.mp t.property
  have un : Subsingleton (↥C) := ⟨fun t u => Subtype.ext (Subtype.ext ((hz t).trans (hz u).symm))⟩
  have single : Summable (fun t : ↥C => f t.val) := summable_of_finite_support (Set.toFinite _)
  have extra : (∑' t : ↥C, f t.val) =
      ‖(if 0 ∈ Λ then innerSL ℂ (v 0) else 0) x +
        (if 0 ∈ Λ then conj b else 0) * z‖^2 := by
    by_cases h : 0 ∈ Λ
    · let u : ↥C := ⟨⟨0,h⟩,fun ne => ne rfl⟩
      rw [tsum_eq_single u (fun t hne => (hne (Subsingleton.elim _ _)).elim)]
      simp [f,row,u,h]
    · have empty : IsEmpty (↥C) := ⟨fun t => h ((hz t) ▸ t.val.property)⟩
      simp [h]
  have sum : Summable f ↔ Summable (fun t : NZ Λ => ‖⟪v t.val,x⟫_ℂ‖^2) := by
    rw [← summable_subtype_and_compl (s := NZ Λ), nz]
    exact and_iff_left single
  rw [← sum]
  refine and_congr_right fun hf => ?_
  have eq := hf.tsum_subtype_add_tsum_subtype_compl (NZ Λ)
  rw [nz,extra] at eq
  simp only [← eq]
#print axioms split

/-- Time zero must be sampled, and the nonzero-mode test uses exactly
the other sample times. Here b is the generator's nonzero component
along the zero eigenvector. -/
theorem with_zero [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (e : ℕ → H) (o : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (range e) : Set H))
    (Λ : Set ℝ) (ht : ∀ z ∈ Λ, 0 ≤ z) (v : ℝ → H) (b : ℂ) (hb : b ≠ 0)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (anti : Antitone s)
    {m : ℕ} (hm : 0 < m) (step : ∀ i, 2*s (i+m) ≤ s i)
    (g : ℕ → ℂ) (hg : Weights s g) (p : ℕ → ↥(NZ Λ) → ℂ)
    (hp : ∀ i z, ‖p i z‖ = Real.exp (-(s i)*z.val.val))
    (hv : ∀ i (z : NZ Λ), ⟪v z.val.val,e i⟫_ℂ = g i * p i z) :
    Full Λ v b ↔ 0 ∈ Λ ∧
      ∃ w : ↥(NZ Λ) → H, (∀ i z, ⟪w z,e i⟫_ℂ = (Real.sqrt (s i) : ℂ) * p i z) ∧
        Test e (fun z => z.val.val) s m w := by
  classical
  have test := width e o hd (fun z : NZ Λ => v z.val) (fun z => z.val.val)
    (fun z => ht _ z.val.property) s hs anti hm step g hg p hp hv
  rw [split,ZeroMode.criterion,test]
  by_cases h : 0 ∈ Λ <;> simp [h,hb]
#print axioms with_zero

end
end Sampling.Orbit
