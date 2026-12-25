import Periodize
import Smooth

open Set Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff Topology InnerProductSpace BoundedContinuousFunction
open Sampling.Periodize
namespace Sampling.Discrete
noncomputable section

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

def signal (a : ℝ) (w : W) : ℤ →ᵇ W :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ => fourier n (a : UnitAddCircle) • w) ‖w‖
    (fun n => by rw [norm_smul,show ‖fourier n (a : UnitAddCircle)‖ = 1 from
      Circle.norm_coe _,one_mul])

omit [CompleteSpace W] in
theorem signal_norm (a : ℝ) (w : W) : ‖signal a w‖ = ‖w‖ := by
  have e (n : ℤ) : ‖signal a w n‖ = ‖w‖ := by
    change ‖fourier n (a : UnitAddCircle) • w‖ = _
    rw [norm_smul,show ‖fourier n (a : UnitAddCircle)‖ = 1 from Circle.norm_coe _,one_mul]
  exact le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun t => (e t).le))
    ((e 0).symm.trans_le ((signal a w).norm_coe_le_norm 0))

variable (L : ℤ → Y →L[ℂ] W)

omit [CompleteSpace Y] in
theorem summable {y : ℤ →ᵇ Y} (h : Summable fun n => ‖L n‖) (t : ℤ) :
    Summable (fun n => L n (y (t+n))) :=
  Summable.of_norm_bounded (h.mul_right ‖y‖) (fun n =>
    ((L n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (y.norm_coe_le_norm _) (norm_nonneg _)))

omit [CompleteSpace Y] in
theorem operator (h : Summable fun n => ‖L n‖) :
    ∃ D : (ℤ →ᵇ Y) →L[ℂ] (ℤ →ᵇ W), ∀ y t, D y t = ∑' n, L n (y (t+n)) := by
  let f := fun (y : ℤ →ᵇ Y) (t : ℤ) => ∑' n, L n (y (t+n))
  have b (y : ℤ →ᵇ Y) (t : ℤ) : ‖f y t‖ ≤ (∑' n, ‖L n‖)*‖y‖ := by
    have ns : Summable fun n => ‖L n (y (t+n))‖ :=
      (h.mul_right ‖y‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
        ((L n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (y.norm_coe_le_norm _) (norm_nonneg _)))
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm ns).trans
      (Summable.tsum_le_tsum (fun n => ((L n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (norm_nonneg _)))
        ns (h.mul_right ‖y‖))
  let T : (ℤ →ᵇ Y) →ₗ[ℂ] (ℤ →ᵇ W) := {
    toFun := fun y => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f y) _ (b y)
    map_add' := by
      intro y z
      ext1 t
      change f (y+z) t = f y t + f z t
      simp only [f,BoundedContinuousFunction.add_apply,map_add,
        (summable L (y:=y) h t).tsum_add (summable L (y:=z) h t)]
    map_smul' := by
      intro c y
      ext1 t
      change f (c • y) t = c • f y t
      simp only [f,BoundedContinuousFunction.smul_apply,map_smul,tsum_const_smul''] }
  have hn : 0 ≤ ∑' n, ‖L n‖ := tsum_nonneg (fun n => norm_nonneg (L n))
  have bd (y) : ‖T y‖ ≤ (∑' n, ‖L n‖)*‖y‖ :=
    (BoundedContinuousFunction.norm_le (mul_nonneg hn (norm_nonneg _))).mpr (b y)
  exact ⟨T.mkContinuous _ bd,fun _ _ => rfl⟩

omit [CompleteSpace Y] in
theorem periodic_sum (g : 𝓢(ℝ,Y →L[ℂ] W)) (hc : HasCompactSupport (g : ℝ → Y →L[ℂ] W))
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (y : Y) (w : W)
    (hg : ∀ n : ℤ, g (a+n) y = (bump (a+n) : ℂ) • w) :
    (∑' n : ℤ, 𝓕 g (n:ℝ) (signal a y n)) = w := by
  let v := fun n : ℤ => 𝓕 g (n:ℝ) (signal a y n)
  have sm : Summable v := by
    simpa only [zero_add] using (summable (fun n : ℤ => 𝓕 g (n:ℝ)) (y:=signal a y) (sampled g) 0)
  apply ext_inner_left ℂ
  intro q
  let P := (innerSL ℂ q).comp (ContinuousLinearMap.apply ℂ W y)
  have h := scalar g hc P a
  have e (n : ℤ) : P (𝓕 g (n:ℝ)) * fourier n (a : UnitAddCircle) = innerSL ℂ q (v n) := by
    change innerSL ℂ q (𝓕 g (n:ℝ) y) * _ =
      innerSL ℂ q (𝓕 g (n:ℝ) (fourier n (a : UnitAddCircle) • y))
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  simp_rw [e] at h
  change innerSL ℂ q (∑' n, v n) = _
  rw [ContinuousLinearMap.map_tsum _ sm,← h]
  have pt (n : ℤ) : P (g (a+n)) = (bump (a+n):ℂ)*⟪q,w⟫_ℂ := by
    change ⟪q,g (a+n) y⟫_ℂ = _
    rw [hg,inner_smul_right]
  simp_rw [pt]
  rw [tsum_eq_sum (s:=({0,-1} : Finset ℤ))]
  · simp only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({-1} : Finset ℤ)),
      Finset.sum_singleton,Int.cast_zero,add_zero,Int.cast_neg,Int.cast_one,← sub_eq_add_neg,
      ← add_mul,← Complex.ofReal_add,partition ha,Complex.ofReal_one,one_mul]
  intro n hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have z : a + (n:ℝ) ≤ -1 ∨ 1 ≤ a + (n:ℝ) := by
    rcases (show n ≤ -2 ∨ 1 ≤ n by omega) with le|le
    · left
      linarith [ha.2,show (n:ℝ) ≤ -2 by exact_mod_cast le]
    right
    linarith [ha.1,show (1:ℝ) ≤ n by exact_mod_cast le]
  rw [vanish z,Complex.ofReal_zero,zero_mul]

def expanded (K : Set ℝ) := K ∪ (fun a : ℝ => a-1) '' K
variable (H : ℝ → W →L[ℂ] Y) (K : Set ℝ)

theorem kernel (hk : IsCompact K) (sub : K ⊆ Icc 0 1)
    (per : ∀ a ∈ K, H (a-1) = H a)
    (sm : ∀ x ∈ expanded K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (gain : ∀ a ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ‖w‖ ≤ c*‖H a w‖) :
    ∃ F : ℤ → Y →L[ℂ] W, (Summable fun n => ‖F n‖) ∧
      ∀ a ∈ K, ∀ w, (∑' n : ℤ, F n (signal a (H a w) n)) = w := by
  have ck : IsCompact (expanded K) := hk.union (hk.image (continuous_id.sub continuous_const))
  have gain' (a : ℝ) (h : a ∈ expanded K) : ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ‖w‖ ≤ c*‖H a w‖ := by
    rcases h with h|⟨x,hx,rfl⟩
    · exact gain a h
    rw [per x hx]
    exact gain x hx
  obtain ⟨f,hf,hc,left⟩ := Smooth.compact H ck sm gain'
  let g := fun x => (bump x:ℂ) • f x
  have cg : HasCompactSupport g := by
    apply hc.mono
    intro x hx h
    apply hx
    change (bump x:ℂ) • f x = 0
    rw [h,smul_zero]
  have dg : ContDiff ℝ ∞ g := by
    have hg : ContDiff ℝ ∞ (fun x => (bump x:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp smooth_bump
    exact hg.smul hf
  let G := cg.toSchwartzMap dg
  refine ⟨fun n => 𝓕 G (n:ℝ),sampled G,fun a ha w => ?_⟩
  apply periodic_sum G cg (sub ha)
  intro n
  change ((bump (a+n):ℂ) • f (a+n)) (H a w) = _
  rw [ContinuousLinearMap.smul_apply]
  by_cases h0 : n = 0
  · subst n
    rw [Int.cast_zero,add_zero,left a (Or.inl ha)]
  by_cases h1 : n = -1
  · subst n
    rw [Int.cast_neg,Int.cast_one,← sub_eq_add_neg]
    have e : f (a-1) (H a w) = w := by
      have g' := left (a-1) (Or.inr ⟨a,ha,rfl⟩) w
      rwa [per a ha] at g'
    rw [e]
  have z : a + (n:ℝ) ≤ -1 ∨ 1 ≤ a + (n:ℝ) := by
    rcases (show n ≤ -2 ∨ 1 ≤ n by omega) with le|le
    · left
      linarith [(sub ha).2,show (n:ℝ) ≤ -2 by exact_mod_cast le]
    right
    linarith [(sub ha).1,show (1:ℝ) ≤ n by exact_mod_cast le]
  rw [vanish z,Complex.ofReal_zero,zero_smul,zero_smul]

def tones : Set ((ℤ →ᵇ Y) × (ℤ →ᵇ W)) :=
  {p | ∃ a ∈ K, ∃ w, p = (signal a (H a w),signal a w)}

/-- Uniform limits of pairs (observed profile, source profile) built by
taking linear combinations of the frequency responses. -/
def pairs := closure (Submodule.span ℂ (tones H K) : Set ((ℤ →ᵇ Y) × (ℤ →ᵇ W)))

omit [CompleteSpace Y] [CompleteSpace W] in
theorem extend (D : (ℤ →ᵇ Y) →L[ℂ] (ℤ →ᵇ W))
    (h : ∀ a ∈ K, ∀ w, D (signal a (H a w)) = signal a w) :
    ∀ p ∈ pairs H K, D p.1 = p.2 := by
  let A : ((ℤ →ᵇ Y) × (ℤ →ᵇ W)) →L[ℂ] (ℤ →ᵇ W) :=
    D.comp (ContinuousLinearMap.fst _ _ _) - ContinuousLinearMap.snd _ _ _
  have sub : Submodule.span ℂ (tones H K) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,w,rfl⟩
    exact sub_eq_zero.mpr (h a ha w)
  let S : Set ((ℤ →ᵇ Y) × (ℤ →ᵇ W)) := {p | D p.1 = p.2}
  have cls : IsClosed S := isClosed_eq (D.continuous.comp continuous_fst) continuous_snd
  have incl : (Submodule.span ℂ (tones H K) : Set ((ℤ →ᵇ Y) × (ℤ →ᵇ W))) ⊆ S := by
    intro p hp
    exact sub_eq_zero.mp (show D p.1 - p.2 = 0 from sub hp)
  exact fun _ hp => closure_minimal incl cls hp

theorem criterion (hk : IsCompact K) (sub : K ⊆ Icc 0 1)
    (per : ∀ a ∈ K, H (a-1) = H a)
    (sm : ∀ x ∈ expanded K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y) :
    (∃ D : (ℤ →ᵇ Y) →L[ℂ] (ℤ →ᵇ W), ∀ p ∈ pairs H K, D p.1 = p.2) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ K, ∀ w, ‖w‖ ≤ c*‖H a w‖ := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨‖D‖,norm_nonneg D,fun a ha w => ?_⟩
    have mem : (signal a (H a w),signal a w) ∈ pairs H K :=
      subset_closure (Submodule.subset_span (show _ ∈ tones H K from ⟨a,ha,w,rfl⟩))
    have e : D (signal a (H a w)) = signal a w := h _ mem
    have b := D.le_opNorm (signal a (H a w))
    rwa [e,signal_norm,signal_norm] at b
  rintro ⟨c,hc,g⟩
  obtain ⟨F,smF,act⟩ := kernel H K hk sub per sm (fun a ha => ⟨c,hc,g a ha⟩)
  obtain ⟨D,hd⟩ := operator F smF
  refine ⟨D,extend H K D ?_⟩
  intro a ha w
  ext1 t
  rw [hd]
  have eq (n : ℤ) : F n (signal a (H a w) (t+n)) =
      fourier t (a : UnitAddCircle) • F n (signal a (H a w) n) := by
    change F n (fourier (t+n) (a : UnitAddCircle) • H a w) =
      _ • F n (fourier n (a : UnitAddCircle) • H a w)
    rw [fourier_add,mul_smul,map_smul]
  simp_rw [eq]
  rw [tsum_const_smul'',act a ha w]
  rfl

#print axioms signal_norm
#print axioms summable
#print axioms operator
#print axioms periodic_sum
#print axioms kernel
#print axioms extend
#print axioms criterion
end
end Sampling.Discrete
