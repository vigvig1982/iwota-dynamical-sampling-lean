import Progress
open Finset
open scoped InnerProductSpace
namespace Sampling.Median
noncomputable section
variable {I : Type*} [Fintype I]

/-- A single order statistic works for every possible clean majority. -/
theorem med (f : I → ℝ) :
    ∃ m : ℝ, ∀ S : Finset I, Fintype.card I < 2*S.card → ∀ c r : ℝ,
      (∀ i ∈ S, |f i-c| ≤ r) → |m-c| ≤ r := by
  classical
  let below (j : I) := univ.filter (fun i => f i ≤ f j)
  let A := univ.filter (fun j => Fintype.card I < 2*(below j).card)
  have winner (S : Finset I) (h : Fintype.card I < 2*S.card) :
      ∃ j ∈ S, j ∈ A := by
    obtain ⟨j,hj,big⟩ := S.exists_max_image f (card_pos.mp (by omega))
    have le : S ⊆ below j := fun i hi => mem_filter.mpr ⟨mem_univ i,big i hi⟩
    exact ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h.trans_le (Nat.mul_le_mul_left _ (card_le_card le))⟩⟩
  by_cases ha : A.Nonempty
  · obtain ⟨j,hj,best⟩ := A.exists_min_image f ha
    refine ⟨f j,fun S h c r bounds => ?_⟩
    obtain ⟨k,hk,ka⟩ := winner S h
    have common : (S ∩ below j).Nonempty := by
      have sum := card_union_add_card_inter S (below j)
      have lim := card_le_univ (S ∪ below j)
      have large := (mem_filter.mp hj).2
      exact card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := common
    obtain ⟨ins,low⟩ := mem_inter.mp hi
    rw [abs_le]
    constructor
    · linarith [(mem_filter.mp low).2,(abs_le.mp (bounds i ins)).1]
    · linarith [best k ka,(abs_le.mp (bounds k hk)).2]
  · refine ⟨0,fun S h => ?_⟩
    obtain ⟨j,_,hj⟩ := winner S h
    exact (ha ⟨j,hj⟩).elim
#print axioms med

theorem components (y : I → ℂ) :
    ∃ m : ℂ, ∀ (S : Finset I) (b u : I → ℂ) (D σ : ℝ),
      Fintype.card I < 2*S.card → (∀ i ∈ S, u i = 0) →
      (∀ i j, ‖b i-b j‖ ≤ D) → (∀ i, ‖y i-b i-u i‖ ≤ 2*σ) →
      ∀ i, ‖y i-m-u i‖ ≤ Real.sqrt 2*(D+2*σ)+2*σ := by
  obtain ⟨p,hp⟩ := med (fun i => (y i).re)
  obtain ⟨q,hq⟩ := med (fun i => (y i).im)
  refine ⟨⟨p,q⟩,fun S b u D σ many clean osc err i => ?_⟩
  have h (j : I) (hj : j ∈ S) : ‖y j-b i‖ ≤ D+2*σ := by
    have e := err j
    rw [clean j hj,sub_zero] at e
    linarith [norm_sub_le_norm_sub_add_norm_sub (y j) (b j) (b i),osc j i]
  have re := hp S many (b i).re (D+2*σ) (fun j hj => (Complex.abs_re_le_norm _).trans (h j hj))
  have im := hq S many (b i).im (D+2*σ) (fun j hj => (Complex.abs_im_le_norm _).trans (h j hj))
  have nn : 0 ≤ D+2*σ := (abs_nonneg _).trans re
  have bd : ‖(⟨p,q⟩:ℂ)-b i‖ ≤ Real.sqrt 2*(D+2*σ) := by
    rw [Complex.norm_def,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    refine ⟨by positivity,?_⟩
    rw [Complex.normSq_apply]
    change (p-(b i).re)*(p-(b i).re)+(q-(b i).im)*(q-(b i).im) ≤ _
    nlinarith [sq_le_sq.mpr (re.trans (le_abs_self _)),sq_le_sq.mpr (im.trans (le_abs_self _))]
  rw [show y i-⟨p,q⟩-u i = (y i-b i-u i)-((⟨p,q⟩:ℂ)-b i) by abel]
  apply (norm_sub_le _ _).trans
  linarith [err i]
#print axioms components

theorem activity {V : Type*} [NormedAddCommGroup V] (u v : V) {E : ℝ} (e : ‖v-u‖ ≤ E) :
    (E < ‖v‖ → u ≠ 0) ∧ (2*E < ‖u‖ → E < ‖v‖) := by
  constructor
  · rintro h rfl
    simp at e
    linarith
  · intro h
    linarith [norm_le_norm_sub_add u v,norm_sub_rev u v]
#print axioms activity

theorem midpoint {l t β : ℝ} (h : t ∈ Set.Ioc l (l+β)) :
    |t-(l+β/2)| ≤ β/2 := by rw [abs_le]; constructor <;> linarith [h.1,h.2]
#print axioms midpoint

theorem amplitude {H Y : Type*} [NormedAddCommGroup H] [NormedAddCommGroup Y]
    (C : H → Y) (f estimate : H) (y u : Y) {S E d τ : ℝ} (hs : 0 ≤ S)
    (inv : ∀ x z, ‖x-z‖ ≤ S*‖C x-C z‖)
    (fit : ∀ x, ‖C estimate-y‖ ≤ ‖C x-y‖ + τ)
    (error : ‖y-u‖ ≤ E) (offset : ‖u-C f‖ ≤ d*‖f‖) :
    ‖estimate-f‖ ≤ S*(2*(E+d*‖f‖)+τ) := by
  apply (inv estimate f).trans
  apply mul_le_mul_of_nonneg_left _ hs
  linarith [norm_sub_le_norm_sub_add_norm_sub (C estimate) y (C f),fit f,
    norm_sub_rev (C f) y,norm_sub_le_norm_sub_add_norm_sub y u (C f)]
#print axioms amplitude

theorem sensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (f : H) (g : I → H) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, ‖T.adjoint (g i)-g i‖ ≤ d) :
    ‖(fun i => ⟪g i,T f⟫_ℂ) - fun i => ⟪g i,f⟫_ℂ‖ ≤ d*‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤d*‖f‖)).mpr
  intro i
  simp only [Pi.sub_apply, ← ContinuousLinearMap.adjoint_inner_left, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
#print axioms sensor
end
end Sampling.Median
