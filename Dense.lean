import Evolution
import IntegerEvolution

open Set Filter Topology Sampling.HalfLine Sampling.Bands
open scoped BoundedContinuousFunction
namespace Sampling.Samples
noncomputable section

variable {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderClosedTopology T]
  {P V : Type*} [MetricSpace P] [MetricSpace V]

/-- A data bound using just the observations on D. -/
def estimate (E : P → (T →ᵇ V) → Prop) (D : Set T) (c : ℝ) :=
  ∀ p q y z, E p y → E q z → ∀ r : ℝ, 0 ≤ r →
    (∀ t ∈ D, dist (y t) (z t) ≤ r) → dist p q ≤ c*r

/-- Replacing the unobserved past by the first available value preserves the constant. -/
theorem same_constant (E : P → (T →ᵇ V) → Prop)
    (past : ∀ p (y z : T →ᵇ V), E p y → y =ᶠ[atTop] z → E p z)
    {D : Set T} {b : T} (dense : Ici b ⊆ closure D) {c : ℝ} (hc : 0 ≤ c) :
    estimate E D c ↔ ∀ p q y z, E p y → E q z → dist p q ≤ c*dist y z := by
  constructor
  · intro h p q y z a d
    exact h p q y z a d _ dist_nonneg fun t _ =>
      BoundedContinuousFunction.dist_coe_le_dist (f:=y) (g:=z) t
  intro h p q y z a d r hr hd
  let clip : C(T,T) := ⟨fun t => max t b,continuous_id.max continuous_const⟩
  have eq : ∀ u : T →ᵇ V, u =ᶠ[atTop] u.compContinuous clip := by
    intro u
    filter_upwards [eventually_ge_atTop b] with t ht
    change u t = u (max t b)
    rw [max_eq_left ht]
  have sub : closure D ⊆ {t | dist (y t) (z t) ≤ r} :=
    closure_minimal hd (isClosed_le (y.continuous.dist z.continuous) continuous_const)
  refine (h p q _ _ (past p y _ a (eq y)) (past q z _ d (eq z))).trans
    (mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.dist_le hr).mpr ?_) hc)
  exact fun t => sub (dense (show max t b ∈ Ici b from le_max_right _ _))

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (B : W →L[ℂ] X) (C : X →L[ℂ] Y)

theorem continuous (F : Flow X) (K : Set ℝ) (hk : IsCompact K)
    {D : Set ℝ} {b : ℝ} (dense : Ici b ⊆ closure D) :
    (∃ c : ℝ, 0 ≤ c ∧ estimate (RealEvolution.experiment F B C K) D c) ↔
      gain (RealEvolution.H F B C) K := by
  rw [← (RealEvolution.criterion F B C K hk).1]
  apply exists_congr
  intro c
  refine and_congr_right fun hc => same_constant _ ?_ dense hc
  rintro p y z ⟨hp,u,x,hu,hy⟩ e
  refine ⟨hp,u,x,hu,hy.congr' ?_⟩
  filter_upwards [e] with t ht
  rw [ht]

theorem discrete {A : X →L[ℂ] X} (ha : spectralRadius ℂ A < 1)
    (K : Set ℝ) (hk : IsCompact K) (sub : K ⊆ Icc 0 1)
    {D : Set ℤ} {b : ℤ} (tail : Ici b ⊆ D) :
    (∃ c : ℝ, 0 ≤ c ∧ estimate (IntegerEvolution.experiment B C A K) D c) ↔
      gain (IntegerEvolution.H A B C) K := by
  rw [← (IntegerEvolution.criterion B C ha K hk sub).1]
  apply exists_congr
  intro c
  refine and_congr_right fun hc => same_constant _ ?_ (tail.trans subset_closure) hc
  rintro p y z ⟨hp,u,x,hx,hu,hy⟩ e
  refine ⟨hp,u,x,hx,hu,hy.congr' ?_⟩
  filter_upwards [e] with t ht
  rw [ht]

#print axioms same_constant
#print axioms continuous
#print axioms discrete
end
end Sampling.Samples


open Set Filter Topology
namespace Sampling.ProfileFigure
noncomputable section

def profile (t : ℝ) := 0.75 * Real.cos t + 0.4 * Real.sin (Real.sqrt 2 * t)
def record (t : ℝ) := profile t + 1.6 * Real.exp (-(t/4))
def response (w : ℝ) : ℂ := (1 + (w:ℂ)*Complex.I)⁻¹

theorem transient : Tendsto (fun t => record t - profile t) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℝ => t/4) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a*4)).mono fun _ ht =>
      (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr ht
  have b := Real.tendsto_exp_neg_atTop_nhds_zero.comp a
  simpa [record, Function.comp_def] using b.const_mul (1.6:ℝ)

theorem magnitude (w : ℝ) : ‖response w‖ = (Real.sqrt (1+w^2))⁻¹ := by
  unfold response
  rw [norm_inv,Complex.norm_def,Complex.normSq_apply]
  simp [pow_two]

theorem band (w : ℝ) :
    (Real.sqrt 10)⁻¹ ≤ ‖response w‖ ↔ w ∈ Icc (-3:ℝ) 3 := by
  rw [magnitude,inv_le_inv₀ (by positivity) (by positivity),
    Real.sqrt_le_sqrt_iff (by norm_num),mem_Icc]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (w-3),sq_nonneg (w+3)]
  rintro ⟨a,b⟩
  nlinarith

theorem minimum : IsLeast ((fun w => ‖response w‖) '' Icc (-3:ℝ) 3) (Real.sqrt 10)⁻¹ := by
  refine ⟨⟨3,⟨by norm_num,le_rfl⟩,?_⟩,?_⟩
  · change ‖response 3‖ = (Real.sqrt 10)⁻¹
    rw [magnitude]
    norm_num
  rintro r ⟨w,hw,rfl⟩
  exact (band w).mpr hw

#print axioms transient
#print axioms magnitude
#print axioms band
#print axioms minimum
end
end Sampling.ProfileFigure
