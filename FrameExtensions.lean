import Fixed

open Set Filter Topology
open scoped InnerProductSpace lp
open Sampling.Columns
namespace Sampling.Weights
noncomputable section

variable {I H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem scale (y : ℕ → Y) (h : Stable y) (r : ℕ → ℂ) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (b : ∀ i, l ≤ ‖r i‖ ∧ ‖r i‖ ≤ u) :
    Stable (fun i => r i • y i) := by
  obtain ⟨a,B,ha,hB,v⟩ := h
  refine ⟨a*l^2,B*u^2,by positivity,by positivity,fun S c => ?_⟩
  let d := fun i => c i * r i
  have e : mix (fun i => r i • y i) S c = mix y S d := by
    simp only [mix,d,mul_smul]
  have lo : l^2 * mass S c ≤ mass S d := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold d
    rw [norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (b i).1 2) (sq_nonneg _)
  have hi : mass S d ≤ u^2 * mass S c := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold d
    rw [norm_mul,mul_pow,mul_comm (u^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b i).2 2) (sq_nonneg _)
  rw [e,mul_assoc,mul_assoc B]
  exact ⟨(mul_le_mul_of_nonneg_left lo ha.le).trans (v S d).1,
    (v S d).2.trans (mul_le_mul_of_nonneg_left hi hB.le)⟩

variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] (e : ℕ → H)
    (o : Orthonormal ℂ e) (hd : Dense (Submodule.span ℂ (range e) : Set H))

include o hd in
theorem forward (v w : I → H) (r : ℕ → ℂ) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (b : ∀ i, l ≤ ‖r i‖ ∧ ‖r i‖ ≤ u)
    (rel : ∀ i t, ⟪w t,e i⟫_ℂ = r i * ⟪v t,e i⟫_ℂ)
    (fr : SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2)) :
    SumFrame (fun t x => ‖⟪w t,x⟫_ℂ‖^2) := by
  obtain ⟨y,hy,st⟩ := from_frame o fr
  refine to_frame o hd ?_ (scale y st r hl hu b)
  intro i t
  change r i * y i t = _
  rw [hy i t,rel i t]

include o hd in
theorem diagonal_iff (v w : I → H) (r : ℕ → ℂ) {l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (b : ∀ i, l ≤ ‖r i‖ ∧ ‖r i‖ ≤ u)
    (rel : ∀ i t, ⟪w t,e i⟫_ℂ = r i * ⟪v t,e i⟫_ℂ) :
    SumFrame (fun t x => ‖⟪w t,x⟫_ℂ‖^2) ↔ SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) := by
  refine ⟨forward e o hd w v (fun i => (r i)⁻¹) (inv_pos.mpr hu) (inv_pos.mpr hl) ?_ ?_,
    forward e o hd v w r hl hu b rel⟩
  · intro i
    have pos := hl.trans_le (b i).1
    rw [norm_inv]
    exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le pos (b i).2,
      by simpa only [one_div] using one_div_le_one_div_of_le hl (b i).1⟩
  intro i t
  rw [rel,inv_mul_cancel_left₀ (norm_pos_iff.mp (hl.trans_le (b i).1))]

#print axioms scale
#print axioms forward
#print axioms diagonal_iff
end
end Sampling.Weights


open scoped InnerProductSpace
namespace Sampling.ZeroMode
noncomputable section

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : I → H) (J : H →L[ℂ] ℂ) (b : ℂ)

/-- Squared Hilbert norm on H ⊕ ℂ. The single extra row at time
zero is J x + b z. For a missing row take J = 0 and b = 0. -/
def joined : Prop := ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ (x : H) (z : ℂ),
  Summable (fun t => ‖⟪v t,x⟫_ℂ‖^2) ∧
  a * (‖x‖^2 + ‖z‖^2) ≤ (∑' t, ‖⟪v t,x⟫_ℂ‖^2) + ‖J x + b*z‖^2 ∧
  (∑' t, ‖⟪v t,x⟫_ℂ‖^2) + ‖J x + b*z‖^2 ≤ B * (‖x‖^2 + ‖z‖^2)

theorem bound (x : H) (z : ℂ) :
    ‖J x + b*z‖^2 ≤ 2*‖J‖^2*‖x‖^2 + 2*‖b‖^2*‖z‖^2 := by
  have h := (norm_add_le (J x) (b*z)).trans (add_le_add (J.le_opNorm x) (norm_mul b z).le)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖J‖*‖x‖-‖b‖*‖z‖)]

theorem lower (x : H) (z : ℂ) :
    ‖b‖^2 * ‖z‖^2 ≤ 2*‖J‖^2*‖x‖^2 + 2*‖J x + b*z‖^2 := by
  rw [← mul_pow,← norm_mul]
  have h := norm_sub_le (J x + b*z) (J x)
  rw [add_sub_cancel_left] at h
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (h.trans (add_le_add le_rfl (J.le_opNorm x))) 2).trans
  nlinarith [sq_nonneg (‖J‖*‖x‖-‖J x + b*z‖)]

theorem criterion :
    joined v J b ↔ b ≠ 0 ∧ SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) := by
  constructor
  · rintro ⟨a,B,ha,hB,h⟩
    have hb : b ≠ 0 := by
      intro e
      have bad := (h 0 1).2.1
      simp [e] at bad
      exact ha.not_ge bad
    refine ⟨hb,a,B,ha,hB,fun x => ⟨(h x 0).1,?_,?_⟩⟩
    · let z := -(J x)/b
      have r : b*z = -(J x) := by unfold z; rw [mul_div_cancel₀ _ hb]
      have c := (h x z).2.1
      simp only [r,add_neg_cancel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,add_zero] at c
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ha.le).trans c
    have c := (h x 0).2.2
    simp at c
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans c
  rintro ⟨hb,a,B,ha,hB,h⟩
  have pos : 0 < ‖b‖^2 := pow_pos (norm_pos_iff.mpr hb) _
  let k := 1+2*‖J‖^2/‖b‖^2
  have hk : 0 < k := by unfold k; positivity
  let c := min (a/k) (‖b‖^2/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have c1 : c*k ≤ a := (le_div_iff₀ hk).mp (min_le_left _ _)
  have c2 : c*(2/‖b‖^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp (min_le_right _ _)
  refine ⟨c,B+2*‖J‖^2+2*‖b‖^2,hc,by positivity,fun x z => ⟨(h x).1,?_,?_⟩⟩
  · have aux : ‖x‖^2+‖z‖^2 ≤ k*‖x‖^2 + (2/‖b‖^2)*‖J x+b*z‖^2 := by
      unfold k
      field_simp
      nlinarith [lower J b x z]
    apply (mul_le_mul_of_nonneg_left aux hc.le).trans
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add ((mul_le_mul_of_nonneg_right c1 (sq_nonneg _)).trans (h x).2.1)
      ((mul_le_mul_of_nonneg_right c2 (sq_nonneg _)).trans (one_mul _).le)
  apply (add_le_add (h x).2.2 (bound J b x z)).trans
  nlinarith [mul_nonneg hB.le (sq_nonneg ‖z‖),
    mul_nonneg (sq_nonneg ‖J‖) (sq_nonneg ‖z‖),
    mul_nonneg (sq_nonneg ‖b‖) (sq_nonneg ‖x‖)]

#print axioms bound
#print axioms lower
#print axioms criterion
end
end Sampling.ZeroMode


open MeasureTheory Set Filter Sampling.Transport
open scoped InnerProductSpace ENNReal
namespace Sampling.Threshold
noncomputable section

def readout (x : H) (t : ℝ) := ‖sensor (shift t x)‖^2

theorem regular (x : H) : Continuous (readout x) :=
  (sensor.continuous.comp (strong x)).norm.pow 2

theorem mono (x : H) {a b c d : ℝ} (h : c ≤ a) (j : a ≤ b) (k : b ≤ d) :
    (∫ t in a..b, readout x t) ≤ ∫ t in c..d, readout x t :=
  intervalIntegral.integral_mono_interval h j k
    (Eventually.of_forall fun _ => sq_nonneg _) ((regular x).intervalIntegrable _ _)

theorem upper (x : H) {a b : ℝ} (h : a ≤ b) :
    (∫ t in a..b, readout x t) ≤ (b-a)*‖x‖^2 := by
  have bound : (∫ t in a..b, readout x t) ≤ ∫ _t in a..b, ‖x‖^2 := by
    apply intervalIntegral.integral_mono_on h ((regular x).intervalIntegrable _ _) intervalIntegrable_const
    intro t _
    exact pow_le_pow_left₀ (norm_nonneg _) ((contract _).trans (isometry t x).le) 2
  rwa [intervalIntegral.integral_const,smul_eq_mul] at bound

theorem lower (x : H) {L : ℝ} (h : 2 < L) :
    (L-2)/4*‖x‖^2 ≤ ∫ t in (0:ℝ)..L, readout x t := by
  let b := L-2
  have hb : 0 ≤ b := by unfold b; linarith
  have ci := (regular x).intervalIntegrable 0 b (μ:=volume)
  have cj : IntervalIntegrable (fun t => readout x (t+2)) volume 0 b :=
    (show Continuous (fun t => readout x (t+2)) from
      (regular x).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have low : (∫ _t in (0:ℝ)..b, ‖x‖^2) ≤ ∫ t in (0:ℝ)..b, 2*(readout x t + readout x (t+2)) := by
    apply intervalIntegral.integral_mono_on hb intervalIntegrable_const ((ci.add cj).const_mul 2)
    intro t _
    have a := cover (shift t x)
    rw [isometry,← group_law,add_comm 2 t] at a
    exact a
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ci cj,intervalIntegral.integral_comp_add_right (readout x) 2,
    zero_add,show b+2 = L by unfold b; ring] at low
  have a := mono x (le_refl 0) hb (show b ≤ L by unfold b; linarith)
  have r := mono x (show (0:ℝ) ≤ 2 by norm_num) h.le (le_refl L)
  unfold b at a low
  linarith

theorem missed {b : ℝ} (hb : 0 ≤ b) (lt : b < 2) :
    ∃ x : H, 0 < ‖x‖ ∧ (∫ t in (0:ℝ)..b, readout x t) = 0 := by
  have hm : MeasurableSet (Ioo b 2) := measurableSet_Ioo
  have hf : volume (Ioo b 2) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let x : H := indicatorConstLp 2 hm hf (1:ℂ)
  refine ⟨x,?_,?_⟩
  · unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.volume_real_Ioo]
    rw [max_eq_left (sub_nonneg.mpr lt.le),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (sub_pos.mpr lt) _
  have off (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) : sensor (shift t x) = 0 := by
    change mask (shift t x) = 0
    apply Lp.ext
    have hx : (x : ℝ → ℂ) =ᵐ[volume] (Ioo b 2).indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [masked (shift t x),trans t x,(mp t).quasiMeasurePreserving.ae hx,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu hv hw hz
    change x (u+t) = (Ioo b 2).indicator (fun _ => (1:ℂ)) (u+t) at hw
    rw [hu,hz]
    by_cases h : u ∈ obsSet
    · have p : u+t ∉ Ioo b 2 := by
        intro hp
        exact h (show u ∈ Ioo (0:ℝ) 2 from ⟨by linarith [ht.2,hp.1],by linarith [ht.1,hp.2]⟩)
      rw [indicator_of_mem h,hv,hw,indicator_of_notMem p]
      rfl
    · simp [h]
  have same : (∫ t in (0:ℝ)..b, ‖sensor (shift t x)‖^2) = ∫ _t in (0:ℝ)..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    simp [off t ht]
  simpa [readout] using same

/-- At the critical length a sequence of very short supports defeats
every proposed lower bound, even though no fixed gap remains. -/
theorem obstruction {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ 2) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ ∫ t in (0:ℝ)..L, readout x t := by
  rintro ⟨a,ha,h⟩
  let b := max 0 (2-a/2)
  have hb : 0 ≤ b := le_max_left _ _
  have lt : b < 2 := max_lt (by norm_num) (by linarith)
  obtain ⟨x,hx,h0⟩ := missed hb lt
  have cut := intervalIntegral.integral_add_adjacent_intervals
    ((regular x).intervalIntegrable 0 b (μ:=volume)) ((regular x).intervalIntegrable b 2)
  rw [h0,zero_add] at cut
  have u := (h x).trans (mono x (le_refl 0) hl hu)
  rw [← cut] at u
  have g : 2-b < a := by linarith [show 2-a/2 ≤ b from le_max_right _ _]
  exact (mul_lt_mul_of_pos_right g (pow_pos hx 2)).not_ge (u.trans (upper x lt.le))

theorem sharp :
    ∃ (w : Set H) (_ : Countable w) (g : w → H) (V : ℝ → H →L[ℂ] H),
    (∀ x, V 0 x = x) ∧ (∀ s t x, V (s+t) x = V s (V t x)) ∧
    (∀ x, Continuous (fun t => V t x)) ∧ (∀ t x, ‖V t x‖ = ‖x‖) ∧
    (∀ x, ∃ r : ℝ, HasSum (fun i => ‖⟪x,g i⟫_ℂ‖^2) r ∧ r ≤ ‖x‖^2) ∧
    ∀ L : ℝ, 0 ≤ L →
      ((∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ (∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,V t (g i)⟫_ℂ‖^2) ∧
        (∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,V t (g i)⟫_ℂ‖^2) ≤ L*‖x‖^2) ↔ 1/2 < L) := by
  obtain ⟨w,cw,g,U,z,law,ct,un,hs,_⟩ := scalar_translation
  refine ⟨w,cw,g,fun t => U (4*t),by simpa using z,?_,?_,fun _ => un _,?_,?_⟩
  · intro s t x
    simp only [mul_add,law]
  · exact fun x => (ct x).comp (continuous_const.mul continuous_id)
  · intro x
    have a := hs 0 x
    simp only [z,translation_counterexample.1] at a
    exact ⟨_,a,pow_le_pow_left₀ (norm_nonneg _) (contract x) 2⟩
  intro L hl
  have eq (x : H) : (∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,U (4*t) (g i)⟫_ℂ‖^2) =
      (4:ℝ)⁻¹ * ∫ t in (0:ℝ)..4*L, readout x t := by
    have e (t : ℝ) : (∑' i, ‖⟪x,U (4*t) (g i)⟫_ℂ‖^2) = readout x (4*t) := (hs _ _).tsum_eq
    simp_rw [e]
    rw [intervalIntegral.integral_comp_mul_left (readout x) (by norm_num : (4:ℝ) ≠ 0),
      mul_zero,smul_eq_mul]
  simp_rw [eq]
  constructor
  · rintro ⟨a,ha,h⟩
    by_contra! le
    apply obstruction (L:=4*L) (by linarith) (by linarith)
    exact ⟨4*a,by positivity,fun x => by linarith [(h x).1]⟩
  intro l
  refine ⟨(4*L-2)/16,by linarith,fun x => ?_⟩
  constructor
  · linarith [lower x (L:=4*L) (by linarith)]
  linarith [upper x (show (0:ℝ) ≤ 4*L by linarith)]

#print axioms regular
#print axioms mono
#print axioms upper
#print axioms lower
#print axioms missed
#print axioms obstruction
#print axioms sharp
end
end Sampling.Threshold

