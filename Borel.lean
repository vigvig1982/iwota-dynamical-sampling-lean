import Progress
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
open CompactlySupported
namespace Sampling.Borel
noncomputable section
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (F : C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

def embed (f : C_c(K,ℝ)) : C(K,ℂ) :=
  ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

def form (x : H) : C_c(K,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪x,F (embed f) x⟫_ℂ).re
  map_add' f g := by
    have h : embed (f+g) = embed f + embed g := by
      ext z
      exact Complex.ofReal_add _ _
    rw [h,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' c f := by
    have h : embed (c • f) = (c:ℂ) • embed f := by
      ext z
      exact Complex.ofReal_mul _ _
    rw [h,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right]
    simp

omit [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K] in
theorem square_value (x : H) (f : C_c(K,ℝ)) (g : C(K,ℂ))
    (eq : ∀ z, (f z : ℂ) = conj (g z) * g z) :
    form F x f = ‖F g x‖^2 := by
  have e : embed f = star g * g := by
    ext z
    exact eq z
  change (⟪x,F (embed f) x⟫_ℂ).re = _
  rw [e,map_mul,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

def functional (x : H) : C_c(K,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (form F x) (by
    intro f hf
    let g : C(K,ℂ) := ⟨fun z => Real.sqrt (f z),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
    refine (square_value F x f g ?_).symm ▸ sq_nonneg _
    intro z
    change (f z : ℂ) = conj (↑(Real.sqrt (f z)) : ℂ) * ↑(Real.sqrt (f z))
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hf z)])

def scalar (x : H) : Measure K := RealRMK.rieszMeasure (functional F x)

instance finite_scalar (x : H) : IsFiniteMeasure (scalar F x) := by
  unfold scalar
  infer_instance

theorem square_integral (x : H) (g : C(K,ℂ)) :
    (∫ z, ‖g z‖^2 ∂scalar F x) = ‖F g x‖^2 := by
  let f : C_c(K,ℝ) := ⟨⟨fun z => ‖g z‖^2,g.continuous.norm.pow 2⟩, HasCompactSupport.of_compactSpace _⟩
  refine (RealRMK.integral_rieszMeasure (functional F x) f).trans (square_value F x f g ?_)
  intro z
  change (↑(‖g z‖^2) : ℂ) = _
  rw [Complex.conj_mul',Complex.ofReal_pow]

theorem cyclic_norm (x : H) (g : C(K,ℂ)) :
    ‖ContinuousMap.toLp 2 (scalar F x) ℂ g‖ = ‖F g x‖ := by
  let μ := scalar F x
  let y := ContinuousMap.toLp 2 μ ℂ g
  have eq : (‖y‖^2 : ℝ) = ‖F g x‖^2 := by
    rw [← square_integral]
    change ‖y‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) y y)]
    apply integral_congr_ae
    filter_upwards [show (y : K → ℂ) =ᵐ[μ] g from ContinuousMap.coeFn_toLp μ g] with z hz
    rw [hz,← InnerProductSpace.norm_sq_eq_re_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq


def Admissible (f : K → ℂ) : Prop := Measurable f ∧ ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem Admissible.mul {f g : K → ℂ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (f*g) := by
  obtain ⟨a,ma,ha⟩ := hf
  obtain ⟨b,mb,hb⟩ := hg
  exact ⟨a.mul b,ma*mb,fun z => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (ha z) (hb z) (norm_nonneg _) ((norm_nonneg _).trans (ha z))⟩

omit [T2Space K] in
theorem allowed (g : C(K,ℂ)) : Admissible g :=
  ⟨g.continuous.measurable,‖g‖,g.norm_coe_le_norm⟩

variable {f g : K → ℂ} {μ ν : Measure K}
def view (μ : Measure K) (f : K → ℂ) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem viewed (μ : Measure K) [IsFiniteMeasure μ] (hf : Admissible f) :
    (view μ f : K → ℂ) =ᵐ[μ] f := by
  obtain ⟨me,M,b⟩ := hf
  have hi : MemLp f 2 μ := MemLp.of_bound me.aestronglyMeasurable M (Eventually.of_forall b)
  rw [view,dif_pos hi]
  exact hi.coeFn_toLp

omit [T2Space K] in
theorem view_cont (μ : Measure K) [IsFiniteMeasure μ] (u : C(K,ℂ)) :
    view μ u = ContinuousMap.toLp 2 μ ℂ u := by
  apply Lp.ext
  exact (viewed μ (allowed u)).trans (ContinuousMap.coeFn_toLp μ u).symm

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem view_sub (μ : Measure K) [IsFiniteMeasure μ] (hf : Admissible f) (hg : Admissible g) :
    (⇑(view μ f - view μ g)) =ᵐ[μ] (f-g) := by
  filter_upwards [Lp.coeFn_sub (view μ f) (view μ g),viewed μ hf,viewed μ hg] with z h e a
  exact h.trans (congrArg₂ (· - ·) e a)

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem error_mono [IsFiniteMeasure μ] [IsFiniteMeasure ν] (le : μ ≤ ν)
    (hf : Admissible f) (hg : Admissible g) :
    ‖view μ f - view μ g‖ ≤ ‖view ν f - view ν g‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  rw [eLpNorm_congr_ae (view_sub μ hf hg),eLpNorm_congr_ae (view_sub ν hf hg)]
  exact eLpNorm_mono_measure _ le

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem error_prod (μ : Measure K) [IsFiniteMeasure μ]
    (hf : Admissible f) (hg : Admissible g) {b : K → ℂ} (hb : Admissible b)
    {M : ℝ} (bd : ∀ z, ‖b z‖ ≤ M) :
    ‖view μ (b*f) - view μ (b*g)‖ ≤ M * ‖view μ f - view μ g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [view_sub μ (hb.mul hf) (hb.mul hg),view_sub μ hf hg] with z h e
  simp only [h,e,Pi.sub_apply,Pi.mul_apply,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (bd z) (norm_nonneg _)


variable (F : C(K,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
def atVec (x : H) : C(K,ℂ) →ₗ[ℂ] H where
  toFun g := F g x
  map_add' g b := by rw [map_add]; rfl
  map_smul' a g := by rw [map_smul]; rfl

def cyclic (x : H) : Lp ℂ 2 (scalar F x) →L[ℂ] H :=
  (atVec F x).extendOfNorm (ContinuousMap.toLp 2 (scalar F x) ℂ).toLinearMap

instance regular_scalar (x : H) : Measure.Regular (scalar F x) := by
  unfold scalar
  infer_instance

theorem cyclic_eval (x : H) (g : C(K,ℂ)) :
    cyclic F x (view (scalar F x) g) = F g x := by
  rw [view_cont]
  refine LinearMap.extendOfNorm_eq (f := atVec F x)
    (e := (ContinuousMap.toLp 2 (scalar F x) ℂ).toLinearMap)
    (ContinuousMap.toLp_denseRange ℂ _ ℂ (by simp)) ⟨1,fun u => ?_⟩ g
  change ‖F u x‖ ≤ 1 * ‖ContinuousMap.toLp 2 (scalar F x) ℂ u‖
  rw [cyclic_norm,one_mul]

theorem cyclic_bound (x : H) (y : Lp ℂ 2 (scalar F x)) :
    ‖cyclic F x y‖ ≤ ‖y‖ := by
  exact (LinearMap.norm_extendOfNorm_apply_le (f := atVec F x)
    (e := (ContinuousMap.toLp 2 (scalar F x) ℂ).toLinearMap)
    (ContinuousMap.toLp_denseRange ℂ _ ℂ (by simp)) 1 (fun u =>
      show ‖F u x‖ ≤ 1 * ‖ContinuousMap.toLp 2 (scalar F x) ℂ u‖ by rw [cyclic_norm,one_mul]) y).trans_eq
        (one_mul _)

def act (f : K → ℂ) (x : H) := cyclic F x (view (scalar F x) f)

theorem act_bound (hf : Admissible f) {M : ℝ} (bd : ∀ z, ‖f z‖ ≤ M) (x : H) :
    ‖act F f x‖ ≤ M*‖x‖ := by
  apply (cyclic_bound F x _).trans
  have one : ‖view (scalar F x) (1 : C(K,ℂ))‖ = ‖x‖ := by
    rw [view_cont,cyclic_norm,map_one,ContinuousLinearMap.one_apply]
  rw [← one]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [viewed (scalar F x) hf,viewed (scalar F x) (allowed (1 : C(K,ℂ)))] with z h e
  rw [h,e,ContinuousMap.one_apply,norm_one,mul_one]
  exact bd z

theorem approximate (μ : Measure K) [μ.WeaklyRegular] [IsFiniteMeasure μ] (f : K → ℂ) :
    ∃ u : ℕ → C(K,ℂ), Tendsto (fun n => view μ (u n)) atTop (𝓝 (view μ f)) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp) (view μ f))
  choose u hu using hv
  exact ⟨u,by simp_rw [view_cont,hu];exact h⟩

omit [T2Space K] in
theorem smaller [IsFiniteMeasure μ] [IsFiniteMeasure ν] (le : μ ≤ ν) (hf : Admissible f)
    {u : ℕ → C(K,ℂ)} (lim : Tendsto (fun n => view ν (u n)) atTop (𝓝 (view ν f))) :
    Tendsto (fun n => view μ (u n)) atTop (𝓝 (view μ f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) (fun n => error_mono le (allowed (u n)) hf)

theorem tendsto_eval (hf : Admissible f) (x : H) [IsFiniteMeasure ν] (le : scalar F x ≤ ν)
    {u : ℕ → C(K,ℂ)} (lim : Tendsto (fun n => view ν (u n)) atTop (𝓝 (view ν f))) :
    Tendsto (fun n => F (u n) x) atTop (𝓝 (act F f x)) := by
  have h := ((cyclic F x).continuous.tendsto _).comp (smaller le hf lim)
  simpa only [Function.comp_def,cyclic_eval] using h


theorem act_add (hf : Admissible f) (x y : H) :
    act F f (x+y) = act F f x + act F f y := by
  obtain ⟨u,hu⟩ := approximate (scalar F x + scalar F y + scalar F (x+y)) f
  have a := tendsto_eval F hf x (Measure.le_add_right (Measure.le_add_right le_rfl)) hu
  have b := tendsto_eval F hf y (Measure.le_add_right (Measure.le_add_left le_rfl)) hu
  have c := tendsto_eval F hf (x+y) (Measure.le_add_left le_rfl) hu
  simp only [map_add] at c
  exact tendsto_nhds_unique c (a.add b)

theorem act_smul (hf : Admissible f) (c : ℂ) (x : H) :
    act F f (c • x) = c • act F f x := by
  obtain ⟨u,hu⟩ := approximate (scalar F x + scalar F (c • x)) f
  have a := tendsto_eval F hf x (Measure.le_add_right le_rfl) hu
  have b := tendsto_eval F hf (c • x) (Measure.le_add_left le_rfl) hu
  simp only [map_smul] at b
  exact tendsto_nhds_unique b (tendsto_const_nhds.smul a)

def op (f : K → ℂ) (hf : Admissible f) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({toFun := act F f, map_add' := act_add F hf, map_smul' := act_smul F hf} : H →ₗ[ℂ] H)
    hf.2.choose (act_bound F hf hf.2.choose_spec)

theorem op_extends (u : C(K,ℂ)) : op F u (allowed u) = F u :=
  ContinuousLinearMap.ext fun x => cyclic_eval F x u

theorem op_bound (hf : Admissible f) {M : ℝ} (hp : 0 ≤ M) (bd : ∀ z, ‖f z‖ ≤ M) :
    ‖op F f hf‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hp (act_bound F hf bd)

theorem product_limit (hf : Admissible f) (hg : Admissible g) (x : H)
    {u : ℕ → C(K,ℂ)} (lim : Tendsto (fun n => view (scalar F x) (u n)) atTop
        (𝓝 (view (scalar F x) g))) :
    Tendsto (fun n => act F (f * (u n : K → ℂ)) x) atTop (𝓝 (act F (f*g) x)) := by
  apply ((cyclic F x).continuous.tendsto _).comp
  rw [tendsto_iff_norm_sub_tendsto_zero] at lim ⊢
  obtain ⟨M,bd⟩ := hf.2
  have h := (tendsto_const_nhds (x := M)).mul lim
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _)
    (fun n => error_prod _ (allowed (u n)) hg hf bd)

theorem product_cont (hf : Admissible f) (u : C(K,ℂ)) (x : H) :
    act F f (F u x) = act F (f * (u : K → ℂ)) x := by
  obtain ⟨b,hb⟩ := approximate (scalar F x + scalar F (F u x)) f
  have a := tendsto_eval F hf _ (Measure.le_add_left le_rfl) hb
  have c := product_limit F (allowed u) hf x (smaller (Measure.le_add_right le_rfl) hf hb)
  rw [mul_comm (u : K → ℂ) f] at c
  refine tendsto_nhds_unique a (c.congr' (Eventually.of_forall ?_))
  intro n
  change act F (⇑(u*b n)) x = _
  rw [mul_comm, show act F (⇑(b n*u)) x = F (b n*u) x from cyclic_eval F x (b n*u),
    map_mul,ContinuousLinearMap.mul_apply]

theorem op_mul (hf : Admissible f) (hg : Admissible g) :
    op F (f*g) (hf.mul hg) = (op F f hf).comp (op F g hg) := by
  ext x
  obtain ⟨u,hu⟩ := approximate (scalar F x) g
  have a := product_limit F hf hg x hu
  have c := ((op F f hf).continuous.tendsto _).comp (tendsto_eval F hg x le_rfl hu)
  exact tendsto_nhds_unique a (c.congr' (Eventually.of_forall fun n => product_cont F hf (u n) x))


theorem op_plus (hf : Admissible f) (hg : Admissible g) (hs : Admissible (f+g)) :
    op F (f+g) hs = op F f hf + op F g hg := by
  ext x
  have e : view (scalar F x) (f+g) = view (scalar F x) f + view (scalar F x) g := by
    apply Lp.ext
    filter_upwards [viewed _ hs,viewed _ hf,viewed _ hg,Lp.coeFn_add (view (scalar F x) f)
      (view (scalar F x) g)] with z h a b k
    exact (h.trans (congrArg₂ (· + ·) a.symm b.symm)).trans k.symm
  change cyclic F x (view (scalar F x) (f+g)) = _ + _
  rw [e,map_add]
  rfl

theorem op_scale (c : ℂ) (hf : Admissible f) (hs : Admissible (c • f)) :
    op F (c • f) hs = c • op F f hf := by
  ext x
  have e : view (scalar F x) (c • f) = c • view (scalar F x) f := by
    apply Lp.ext
    filter_upwards [viewed _ hs,viewed _ hf,Lp.coeFn_smul c (view (scalar F x) f)] with z h a k
    exact (h.trans (congrArg (c • ·) a.symm)).trans k.symm
  change cyclic F x (view (scalar F x) (c • f)) = c • op F f hf x
  rw [e,map_smul]
  rfl

omit [CompactSpace K] [T2Space K] [BorelSpace K] [TopologicalSpace K] in
theorem conjugate (hf : Admissible f) : Admissible (star f) := by
  obtain ⟨hf,M,bd⟩ := hf
  exact ⟨Complex.continuous_conj.measurable.comp hf,M,fun z => by simpa using bd z⟩

omit [T2Space K] in
theorem conj_lim [IsFiniteMeasure μ] (hf : Admissible f)
    {u : ℕ → C(K,ℂ)} (lim : Tendsto (fun n => view μ (u n)) atTop (𝓝 (view μ f))) :
    Tendsto (fun n => view μ (star (⇑(u n)))) atTop (𝓝 (view μ (star f))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at lim ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => norm_nonneg _) ?_
  intro n
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [view_sub μ (conjugate (allowed (u n))) (conjugate hf),view_sub μ (allowed (u n)) hf]
    with z h e
  rw [h,e,Pi.sub_apply,Pi.sub_apply,Pi.star_apply,Pi.star_apply,← star_sub,norm_star]

set_option maxHeartbeats 500000 in
theorem op_star (hf : Admissible f) :
    op F (star f) (conjugate hf) = ContinuousLinearMap.adjoint (op F f hf) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  obtain ⟨u,hu⟩ := approximate (scalar F x + scalar F y) f
  have a := tendsto_eval F hf y (Measure.le_add_left le_rfl) hu
  have cv : Tendsto (fun n => view (scalar F x + scalar F y) ⇑(star (u n))) atTop
      (𝓝 (view (scalar F x + scalar F y) (star f))) := conj_lim hf hu
  have b := tendsto_eval F (conjugate hf) x (u := fun n => star (u n)) (Measure.le_add_right le_rfl) cv
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪y,act F (star f) x⟫_ℂ = ⟪act F f y,x⟫_ℂ
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) b) ?_
  refine (a.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))).congr' (Eventually.of_forall ?_)
  intro n
  simp only [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]


theorem op_congr (hf : Admissible f) (hg : Admissible g) (e : f = g) :
    op F f hf = op F g hg := by subst g; rfl

open Multipliers
structure Site (K : Type*) where
  val : K

instance {S : Type*} : TopologicalSpace (Site S) := ⊥
instance {S : Type*} : DiscreteTopology (Site S) := ⟨rfl⟩
instance {S : Type*} [MeasurableSpace S] : MeasurableSpace (Site S) :=
  MeasurableSpace.comap Site.val inferInstance

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K] in
theorem site_meas : Measurable (Site.mk : K → Site K) :=
  by
    rintro _ ⟨s,hs,rfl⟩
    exact hs

variable {D : Set K}
def cut (D : Set K) (a : bounded (Site K)) : K → ℂ :=
  D.indicator fun z => a.val ⟨z⟩

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K] in
theorem cut_bound (D : Set K) (a : bounded (Site K)) (z : K) : ‖cut D a z‖ ≤ ‖a‖ := by
  by_cases hz : z ∈ D
  · rw [cut,indicator_of_mem hz]
    exact a.val.norm_coe_le_norm _
  simp [cut,hz]

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K] in
theorem cut_ok (hd : MeasurableSet D) (a : bounded (Site K)) : Admissible (cut D a) :=
  ⟨(Measurable.comp (show Measurable (a.val : Site K → ℂ) from a.property) site_meas).indicator hd,
    ‖a‖,cut_bound D a⟩

def calculus (hd : MeasurableSet D) : bounded (Site K) →L[ℝ] Operator H :=
  LinearMap.mkContinuous
    ({ toFun := fun a => (op F (cut D a) (cut_ok hd a)).restrictScalars ℝ
       map_add' := by
         intro a b
         have e : cut D (a+b) = cut D a + cut D b := by
           ext z
           by_cases h : z ∈ D
           · simp only [cut,h,indicator_of_mem,Pi.add_apply];rfl
           simp [cut,h]
         have h := op_plus F (cut_ok hd a) (cut_ok hd b) (e ▸ cut_ok hd (a+b))
         have hs := (op_congr F (cut_ok hd (a+b)) _ e).trans h
         rw [hs];rfl
       map_smul' := by
         intro c a
         have e : cut D (c • a) = (c:ℂ) • cut D a := by
           ext z
           by_cases h : z ∈ D
           · simp only [cut,h,indicator_of_mem,Pi.smul_apply]
             exact Complex.real_smul
           simp [cut,h]
         have h := op_scale F (c:ℂ) (cut_ok hd a) (e ▸ cut_ok hd (c • a))
         have hs := (op_congr F (cut_ok hd (c • a)) _ e).trans h
         rw [hs]
         apply ContinuousLinearMap.ext
         intro x
         exact Complex.coe_smul c ((op F (cut D a) (cut_ok hd a)) x)
      } : bounded (Site K) →ₗ[ℝ] Operator H) 1
    (fun a => by
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
      exact act_bound F (cut_ok hd a) (cut_bound D a))

theorem calculus_mul (hd : MeasurableSet D) (a b : bounded (Site K)) (x : H) :
    calculus F hd (a*b) x = calculus F hd b (calculus F hd a x) := by
  have e : cut D (a*b) = cut D b * cut D a := by
    ext z
    by_cases h : z ∈ D
    · simp only [cut,h,indicator_of_mem,Pi.mul_apply]
      exact mul_comm _ _
    simp [cut,h]
  have j := op_mul F (cut_ok hd b) (cut_ok hd a)
  exact DFunLike.congr_fun ((op_congr F (cut_ok hd (a*b)) _ e).trans j) x


def evaluate (u : K → ℂ) : H →L[ℂ] H := by
  classical
  exact if h : Admissible u then op F u h else 0

theorem continuous_rule (v : C(K,ℂ)) : evaluate F v = F v := by
  rw [evaluate,dif_pos (allowed v),op_extends]

/-- The curve uses a fixed logarithm on D. Outside D the value is
zero at positive times, and the time zero operator is the identity. -/
def path (D : Set K) (l : K → ℂ) (t : ℝ) : H →L[ℂ] H :=
  if t = 0 then 1 else
    evaluate F (D.indicator fun z => Complex.exp ((t:ℂ)*l z))

theorem transfer (hd : MeasurableSet D) (l : K → ℂ) (hl : Measurable l)
    {M : ℝ} (hm : 0 ≤ M) (hu : ∀ z, (l z).re ≤ M) (hi : ∀ z, |(l z).im| ≤ M)
    {I : Type*} [Countable I] (g : I → H) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,path F D l t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hL : 0 < L) :
    IntegralFrame (fun i t x => ‖⟪x,path F D l t (g i)⟫_ℂ‖^2) L := by
  have mv : Measurable (Site.val : Site K → K) := Measurable.of_comap_le le_rfl
  let ell : Site K → ℂ := fun z => conj (l z.val)
  have me : Measurable ell := Complex.continuous_conj.measurable.comp (hl.comp mv)
  obtain ⟨U,model⟩ := Multipliers.build me hm
    (fun z => by simpa [ell] using hu z.val) (fun z => by simpa [ell] using hi z.val)
  letI : NormedAlgebra ℚ (bounded (Site K)) := .restrictScalars ℚ ℂ _
  refine measured_spectral_window model (calculus F hd) (calculus_mul F hd)
    (path F D l) (by intro x; simp [path]) ?_ g ht frame L hL
  intro t tp
  let f := D.indicator (fun z => Complex.exp ((t:ℂ)*l z))
  have eq : star f = cut D (U (t:ℂ)) := by
    ext z
    by_cases h : z ∈ D
    · have e : (U (t:ℂ)).val ⟨z⟩ = Complex.exp ((t:ℂ)*conj (l z)) :=
        model.law _ (by simpa using tp) ⟨z⟩
      simp only [cut,f,Pi.star_apply,indicator_of_mem h,e,Complex.star_def,
        ← Complex.exp_conj,map_mul,Complex.conj_ofReal]
    simp [cut,f,h]
  have ok : Admissible f := by
    have a := conjugate (cut_ok hd (U (t:ℂ)))
    rw [← eq,star_star] at a
    exact a
  have e : ContinuousLinearMap.adjoint (evaluate F f) =
      op F (cut D (U (t:ℂ))) (cut_ok hd _) := by
    rw [evaluate,dif_pos ok,← op_star]
    exact op_congr F _ _ eq
  rw [path,if_neg tp.ne']
  exact congrArg (fun A : H →L[ℂ] H => A.restrictScalars ℝ) e


variable {A : H →L[ℂ] H}
def powers (ha : IsStarNormal A) (l : spectrum ℂ A → ℂ) :=
  path (cfcHom (R := ℂ) ha) {z | z.val ≠ 0} l

def principal (ha : IsStarNormal A) (t : ℝ) : H →L[ℂ] H :=
  evaluate (cfcHom (R := ℂ) ha) (fun z => (z.val : ℂ) ^ (t:ℂ))

theorem at_one (ha : IsStarNormal A) (l : spectrum ℂ A → ℂ)
    (branch : ∀ z, z.val ≠ 0 → Complex.exp (l z) = z.val) : powers ha l 1 = A := by
  let v := (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
  have eq : ({z : spectrum ℂ A | z.val ≠ 0}.indicator
      fun z => Complex.exp ((↑(1:ℝ):ℂ) * l z)) = ⇑v := by
    ext z
    by_cases h : z.val = 0
    · rw [indicator_of_notMem (show z ∉ {z : spectrum ℂ A | z.val ≠ 0} from fun e => e h)]
      exact h.symm
    simpa [h] using branch z h
  rw [powers,path,if_neg one_ne_zero,eq,continuous_rule]
  exact cfcHom_id (R := ℂ) ha

theorem principal_eq (ha : IsStarNormal A) (t : ℝ) :
    principal ha t = powers ha (fun z => Complex.log z.val) t := by
  by_cases ht : t = 0
  · subst t
    have e : (fun z : spectrum ℂ A => z.val ^ (↑(0:ℝ):ℂ)) = ⇑(1 : C(spectrum ℂ A,ℂ)) := by
      ext z
      simp
    rw [principal,e,continuous_rule,map_one,powers,path,if_pos rfl]
  rw [principal,powers,path,if_neg ht]
  congr 1
  funext z
  by_cases hz : z.val = 0
  · rw [indicator_of_notMem (show z ∉ {z : spectrum ℂ A | z.val ≠ 0} from fun h => h hz),
        hz,Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ht)]
  rw [indicator_of_mem (show z ∈ {z : spectrum ℂ A | z.val ≠ 0} from hz),
    Complex.cpow_def_of_ne_zero hz,mul_comm]

theorem principal_one (ha : IsStarNormal A) : principal ha 1 = A :=
  (principal_eq ha 1).trans (at_one ha _ (fun _ h => Complex.exp_log h))

/-- No spectral representation, orbit formula or analyticity hypothesis. -/
theorem normal_window [Nontrivial H] (ha : IsStarNormal A)
    (l : spectrum ℂ A → ℂ) (hl : Measurable l)
    (branch : ∀ z, z.val ≠ 0 → Complex.exp (l z) = z.val)
    (zero : ∀ z, z.val = 0 → l z = 0)
    {M : ℝ} (hi : ∀ z, |(l z).im| ≤ M)
    {I : Type*} [Countable I] (g : I → H) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,powers ha l t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hL : 0 < L) :
    IntegralFrame (fun i t x => ‖⟪x,powers ha l t (g i)⟫_ℂ‖^2) L := by
  have hd : MeasurableSet {z : spectrum ℂ A | z.val ≠ 0} :=
    (measurable_subtype_coe (measurableSet_singleton 0)).compl
  refine transfer (cfcHom (R := ℂ) ha) hd l hl (M := max ‖A‖ M)
    ((norm_nonneg _).trans (le_max_left _ _)) ?_ (fun z => (hi z).trans (le_max_right _ _))
    g ht frame L hL
  intro z
  apply le_max_of_le_left
  by_cases h : z.val = 0
  · rw [zero z h,Complex.zero_re]; exact norm_nonneg A
  have b : ‖z.val‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem z.property
  have e := congrArg norm (branch z h)
  rw [Complex.norm_exp] at e
  linarith [Real.add_one_le_exp (l z).re]

theorem principal_window [Nontrivial H] (ha : IsStarNormal A)
    {I : Type*} [Countable I] (g : I → H) {T : ℝ} (ht : 0 < T)
    (frame : IntegralFrame (fun i t x => ‖⟪x,principal ha t (g i)⟫_ℂ‖^2) T)
    (L : ℝ) (hL : 0 < L) :
    IntegralFrame (fun i t x => ‖⟪x,principal ha t (g i)⟫_ℂ‖^2) L := by
  simp_rw [principal_eq] at frame ⊢
  exact normal_window (M := Real.pi) ha (fun z => Complex.log z.val) measurable_subtype_coe.clog
    (fun _ h => Complex.exp_log h) (fun z h => by change Complex.log z.val = 0; rw [h,Complex.log_zero])
    (fun z => by change |(Complex.log z.val).im| ≤ Real.pi;rw [Complex.log_im]; exact Complex.abs_arg_le_pi z.val) g ht frame L hL

#print axioms square_value
#print axioms square_integral
#print axioms cyclic_norm
#print axioms Admissible.mul
#print axioms allowed
#print axioms viewed
#print axioms view_cont
#print axioms view_sub
#print axioms error_mono
#print axioms error_prod
#print axioms cyclic_eval
#print axioms cyclic_bound
#print axioms act_bound
#print axioms approximate
#print axioms smaller
#print axioms tendsto_eval
#print axioms act_add
#print axioms act_smul
#print axioms op_extends
#print axioms op_bound
#print axioms product_limit
#print axioms product_cont
#print axioms op_mul
#print axioms op_plus
#print axioms op_scale
#print axioms conjugate
#print axioms conj_lim
#print axioms op_star
#print axioms op_congr
#print axioms site_meas
#print axioms cut_bound
#print axioms cut_ok
#print axioms calculus_mul
#print axioms continuous_rule
#print axioms transfer
#print axioms at_one
#print axioms principal_eq
#print axioms principal_one
#print axioms normal_window
#print axioms principal_window
end
end Sampling.Borel

