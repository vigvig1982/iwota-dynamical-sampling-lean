import Volterra

open MeasureTheory Set Filter Topology
open Sampling.Volterra
namespace Sampling.Lifting
noncomputable section

variable {X W Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]


/-- A pointwise linear family with a common bound gives an L²-valued
bounded map. The conclusion specifies the actual observable function. -/
theorem bundle (μ : Measure ℝ) [IsFiniteMeasure μ] (f : U →ₗ[ℝ] (ℝ → Y))
    (meas : ∀ x, StronglyMeasurable (f x)) (M : ℝ) (hm : 0 ≤ M)
    (bd : ∀ x t, ‖f x t‖ ≤ M*‖x‖) :
    ∃ A : U →L[ℝ] Lp Y 2 μ, ∀ x, (A x : ℝ → Y) =ᵐ[μ] f x := by
  have mem (x : U) : MemLp (f x) 2 μ :=
    MemLp.of_bound (meas x).aestronglyMeasurable _ (Eventually.of_forall (bd x))
  let g : U →ₗ[ℝ] Lp Y 2 μ := {
    toFun := fun x => (mem x).toLp _
    map_add' := by
      intro x y
      exact (MemLp.toLp_congr (mem (x+y)) ((mem x).add (mem y))
        (EventuallyEq.of_eq (map_add f x y))).trans (MemLp.toLp_add (mem x) (mem y))
    map_smul' := by
      intro c x
      exact (MemLp.toLp_congr (mem (c • x)) ((mem x).const_smul c)
        (EventuallyEq.of_eq (map_smul f c x))).trans (MemLp.toLp_const_smul c (mem x)) }
  let D := (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹)
  have b (x) : ‖g x‖ ≤ (D*M)*‖x‖ := by
    rw [mul_assoc]
    apply Lp.norm_le_of_ae_bound (mul_nonneg hm (norm_nonneg x))
    filter_upwards [(mem x).coeFn_toLp] with t ht
    change ‖(mem x).toLp _ t‖ ≤ _
    rw [ht]
    exact bd x t
  exact ⟨g.mkContinuous _ b, fun x => (mem x).coeFn_toLp⟩

variable (G : Family X) (B : W →L[ℝ] X) (C : X →L[ℝ] Y)

omit [CompleteSpace X] in
theorem free (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ A : X →L[ℝ] Lp Y 2 μ, ∀ x, (A x : ℝ → Y) =ᵐ[μ] fun t => C (G.T t x) := by
  let f : X →ₗ[ℝ] (ℝ → Y) := {
    toFun := fun x t => C (G.T t x)
    map_add' := fun x y => funext fun t => by simp
    map_smul' := fun c x => funext fun t => by simp }
  refine bundle μ f ?_ (‖C‖*G.M) (mul_nonneg (norm_nonneg _) G.positive) ?_
  · intro x
    exact (C.continuous.comp (G.joint.comp (continuous_id.prodMk continuous_const))).stronglyMeasurable
  intro x t
  rw [mul_assoc]
  exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((G.T t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (G.bound _) (norm_nonneg _)))
    (norm_nonneg _))

omit [CompleteSpace X] in
theorem forced (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ D : Lp W 2 μ →L[ℝ] Lp Y 2 μ, ∀ u, (D u : ℝ → Y) =ᵐ[μ] fun t => C (value G B u t) := by
  let f : Lp W 2 μ →ₗ[ℝ] (ℝ → Y) := {
    toFun := fun u t => C (value G B u t)
    map_add' := fun u v => funext fun t => by simp [value_add]
    map_smul' := fun a u => funext fun t => by simp [value_smul] }
  have hn := G.positive
  refine bundle μ f (fun u => C.continuous.comp_stronglyMeasurable (meas_value G B u))
    (‖C‖*(G.M*‖B‖*‖one μ‖)) (by positivity) ?_
  intro u t
  rw [mul_assoc]
  exact (C.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (value_bound G B u t) (norm_nonneg _))

variable [CompleteSpace W] [CompleteSpace Y]

theorem lift_iff {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K) (hs : ‖G.T b‖ < 1) :
    let μ := volume.restrict (Ioc (0:ℝ) b)
    let E := fun u : Lp W 2 μ => ∫ s in (0:ℝ)..b, G.T (b-s) (B (u s))
    ∃ O : X → Lp W 2 μ → Lp Y 2 μ,
      (∀ x u, ∀ᵐ t ∂μ, O x u t =
        C (G.T t x + ∫ s in (0:ℝ)..t, G.T (t-s) (B (u s)))) ∧
      ((∃ R : Lp Y 2 μ →L[ℝ] Lp W 2 μ, ‖R‖ ≤ K ∧
        ∀ (x : ℕ → X) (u : ℕ → Lp W 2 μ) (p : Lp W 2 μ),
        (∀ j, x (j+1) = G.T b (x j)+E (u j)) →
        Tendsto u atTop (𝓝 p) → ∃ y, Tendsto (fun j => O (x j) (u j)) atTop (𝓝 y) ∧ R y = p) ↔
      ∀ x p, x = G.T b x + E p → ‖p‖ ≤ K*‖O x p‖) := by
  let μ := volume.restrict (Ioc (0:ℝ) b)
  obtain ⟨A,ha⟩ := free G C μ
  obtain ⟨D,hd⟩ := forced G B C μ
  refine ⟨fun x u => A x + D u,?_,?_⟩
  · intro x u
    filter_upwards [Lp.coeFn_add (A x) (D u),ha x,hd u,ae_restrict_mem
      (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) b) from measurableSet_Ioc)] with t e a d ht
    rw [e,Pi.add_apply,a,d,map_add,integral_formula G B (show t ∈ Icc (0:ℝ) b from ⟨ht.1.le,ht.2⟩)]
  have eq : (fun u : Lp W 2 μ => ∫ s in (0:ℝ)..b, G.T (b-s) (B (u s))) =
      (endpoint G B μ b : Lp W 2 μ → X) :=
    funext fun u => (integral_formula G B (show b ∈ Icc (0:ℝ) b from ⟨hb.le,le_rfl⟩) u).symm
  rw [eq]
  exact lifted_recovery (G.T b) (endpoint G B μ b) A D hs hk

#print axioms bundle
#print axioms free
#print axioms forced
#print axioms lift_iff
end
end Sampling.Lifting
