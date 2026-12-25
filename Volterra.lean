import Progress

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Sampling.Volterra
noncomputable section

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure ℝ} [IsFiniteMeasure μ]

def one (μ : Measure ℝ) [IsFiniteMeasure μ] : Lp ℝ 2 μ := (memLp_const (1:ℝ)).toLp _

omit [NormedSpace ℝ W] in
theorem l1 (u : Lp W 2 μ) : ∫ s, ‖u s‖ ∂μ ≤ ‖one μ‖ * ‖u‖ := by
  let f := fun s => ‖u s‖
  have hf : MemLp f 2 μ := (Lp.memLp u).norm
  let g := hf.toLp f
  have eq : ∀ᵐ s ∂μ, g s = ‖u s‖ := hf.coeFn_toLp
  have h1 : ∀ᵐ s ∂μ, one μ s = 1 := (memLp_const (μ:=μ) (p:=2) (1:ℝ)).coeFn_toLp
  have id : ⟪one μ,g⟫_ℝ = ∫ s, ‖u s‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eq,h1] with s es es'
    simp [es,es',RCLike.inner_apply]
  have b : ‖g‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [eq] with s es
    simp [es]
  rw [← id]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- The time evolution can be extended constantly outside the block. -/
structure Family (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  T : ℝ → X →L[ℝ] X
  joint : Continuous fun p : ℝ × X => T p.1 p.2
  M : ℝ
  positive : 0 ≤ M
  bound : ∀ t, ‖T t‖ ≤ M

variable (G : Family X) (B : W →L[ℝ] X) (C : X →L[ℝ] Y)

def kernel (t s : ℝ) (w : W) : X := if s ≤ t then G.T (t-s) (B w) else 0

def value (u : Lp W 2 μ) (t : ℝ) := ∫ s, kernel G B t s (u s) ∂μ

omit [CompleteSpace X] [IsFiniteMeasure μ] in
theorem measurable (u : Lp W 2 μ) :
    StronglyMeasurable (fun p : ℝ × ℝ => kernel G B p.1 p.2 (u p.2)) := by
  have hu := B.continuous.comp_stronglyMeasurable
    ((Lp.stronglyMeasurable u).comp_measurable (show Measurable (fun p : ℝ × ℝ => p.2) from measurable_snd))
  have h := G.joint.comp_stronglyMeasurable
    ((continuous_fst.sub continuous_snd).stronglyMeasurable.prodMk hu)
  exact h.indicator (measurableSet_le measurable_snd measurable_fst)

omit [CompleteSpace X] in
theorem meas_value (u : Lp W 2 μ) : StronglyMeasurable (value G B u) :=
  (measurable G B u).integral_prod_right' (ν:=μ)

omit [CompleteSpace X] in
theorem point (t s : ℝ) (w : W) : ‖kernel G B t s w‖ ≤ G.M*‖B‖*‖w‖ := by
  have hn := G.positive
  rw [kernel]
  split
  · apply ((G.T _).le_opNorm _).trans
    rw [mul_assoc]
    exact mul_le_mul (G.bound _) (B.le_opNorm w) (norm_nonneg _) hn
  rw [norm_zero]
  positivity

omit [CompleteSpace X] in
theorem integrable (u : Lp W 2 μ) (t : ℝ) :
    Integrable (fun s => kernel G B t s (u s)) μ := by
  apply ((((Lp.memLp u).integrable (by norm_num)).norm).const_mul (G.M*‖B‖)).mono'
  · exact ((measurable G B u).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun _ => point G B _ _ _

omit [CompleteSpace X] in
theorem value_bound (u : Lp W 2 μ) (t : ℝ) :
    ‖value G B u t‖ ≤ G.M*‖B‖*‖one μ‖*‖u‖ := by
  apply (norm_integral_le_of_norm_le
    (((Lp.memLp u).integrable (by norm_num)).norm.const_mul (G.M*‖B‖))
    (Eventually.of_forall fun s => point G B t s (u s))).trans
  rw [integral_const_mul,mul_assoc (G.M*‖B‖)]
  exact mul_le_mul_of_nonneg_left (l1 u) (mul_nonneg G.positive (norm_nonneg _))

omit [CompleteSpace X] in
theorem value_add (u v : Lp W 2 μ) (t : ℝ) :
    value G B (u+v) t = value G B u t + value G B v t := by
  unfold value
  rw [← integral_add (integrable G B u t) (integrable G B v t)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with s e
  rw [e,Pi.add_apply]
  by_cases h : s ≤ t <;> simp [kernel,h]

omit [CompleteSpace X] [IsFiniteMeasure μ] in
theorem value_smul (u : Lp W 2 μ) (a : ℝ) (t : ℝ) :
    value G B (a • u) t = a • value G B u t := by
  unfold value
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a u] with s e
  by_cases h : s ≤ t <;> simp [kernel,h,e]

def endpoint (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp W 2 μ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun u => value G B u t
      map_add' := fun u v => value_add G B u v t
      map_smul' := fun a u => value_smul G B u a t }
    (G.M*‖B‖*‖one μ‖) (fun u => value_bound G B u t)

omit [CompleteSpace X] in
theorem integral_formula {b t : ℝ} (ht : t ∈ Icc 0 b)
    (u : Lp W 2 (volume.restrict (Ioc 0 b))) :
    value G B u t = ∫ s in (0:ℝ)..t, G.T (t-s) (B (u s)) := by
  have eq : (fun s => kernel G B t s (u s)) =
      (Iic t).indicator (fun s => G.T (t-s) (B (u s))) := by
    ext1 s
    simp only [kernel,indicator,mem_Iic]
  rw [value,eq,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,inf_eq_right.mpr ht.2,intervalIntegral.integral_of_le ht.1]

#print axioms l1
#print axioms measurable
#print axioms meas_value
#print axioms point
#print axioms integrable
#print axioms value_bound
#print axioms value_add
#print axioms value_smul
#print axioms integral_formula
end
end Sampling.Volterra
