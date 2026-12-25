import Progress
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Sampling.HalfCircle
noncomputable section
abbrev G := AddCircle (1:ℝ)
abbrev μ : Measure G := AddCircle.haarAddCircle
abbrev H := Lp ℂ 2 μ

def arc (a b : ℝ) : Set G := (fun x : ℝ => (x : G)) '' Ioo a b

theorem arc_open (a b : ℝ) : IsOpen (arc a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
#print axioms arc_open

def obsSet : Set G := (fun x : ℝ => (x : G)) '' Ico 0 (1/2:ℝ)
theorem obsMeas : MeasurableSet obsSet := by
  have eq : obsSet = insert (0:G) (arc 0 (1/2)) := by
    unfold obsSet arc
    rw [← Ioo_insert_left (by norm_num : (0:ℝ)<1/2),image_insert_eq,AddCircle.coe_zero]
  rw [eq];exact (arc_open _ _).measurableSet.insert _
#print axioms obsMeas

theorem inj {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (e : (s:G) = (t:G)) : s = t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
    (by simpa using hs) (by simpa using ht)).mp e
#print axioms inj

theorem swap (u : G) : u + ((1/2:ℝ):G) ∈ obsSet ↔ u ∉ obsSet := by
  obtain ⟨a,⟨ha,ua⟩,rfl⟩ := AddCircle.eq_coe_Ico u
  rw [← AddCircle.coe_add]
  constructor
  · rintro h ⟨b,⟨l,v⟩,e⟩
    have := inj ⟨l,by linarith⟩ ⟨ha,ua⟩ e
    obtain ⟨c,⟨w,p⟩,f⟩ := h
    have := inj ⟨w,by linarith⟩ ⟨by linarith,by linarith⟩ f
    linarith
  · intro h
    have g : 1/2 ≤ a := le_of_not_gt (fun k => h ⟨a,⟨ha,k⟩,rfl⟩)
    refine ⟨a-1/2,⟨by linarith,by linarith⟩,?_⟩
    calc
      ((a-1/2:ℝ):G) = ((a-1/2:ℝ):G) + 0 := (add_zero _).symm
      _ = ((a-1/2:ℝ):G) + ((1:ℝ):G) := congrArg (fun v : G => ((a-1/2:ℝ):G) + v) (AddCircle.coe_period (1:ℝ)).symm
      _ = (((a-1/2)+1:ℝ):G) := (AddCircle.coe_add (1:ℝ) _ _).symm
      _ = ((a+1/2:ℝ):G) := congrArg (fun v : ℝ => (v:G)) (by ring)
#print axioms swap

def mask (x : H) : H := ((Lp.memLp x).indicator obsMeas).toLp _
lemma masked (x : H) : (mask x : G → ℂ) =ᵐ[μ] obsSet.indicator (x : G → ℂ) :=
  (MemLp.coeFn_toLp _)

lemma contract (x : H) : ‖mask x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [masked x] with u hu
  rw [hu]
  by_cases h : u ∈ obsSet <;> simp [h]

def sensor : H →L[ℂ] H := LinearMap.mkContinuous
  ({ toFun := mask
     map_add' := by
       intro x y
       apply Lp.ext
       filter_upwards [masked (x+y),masked x,masked y,Lp.coeFn_add x y,
         Lp.coeFn_add (mask x) (mask y)] with u h1 h2 h3 h4 h5
       rw [h1,h5,Pi.add_apply,h2,h3]
       by_cases h : u ∈ obsSet
       · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,h4]
         rfl
       · simp [h]
     map_smul' := by
       intro c x
       change mask (c • x) = c • mask x
       apply Lp.ext
       filter_upwards [masked (c • x),masked x,Lp.coeFn_smul c x,
         Lp.coeFn_smul c (mask x)] with u h1 h2 h3 h4
       rw [h1,h4,Pi.smul_apply,h2]
       by_cases h : u ∈ obsSet <;> simp [h,h3]
    } : H →ₗ[ℂ] H) 1 (fun x => by rw [one_mul]; exact contract x)


def tau (t : ℝ) : C(G,G) := ⟨fun u => u+(t:G),continuous_id.add continuous_const⟩
lemma mp (t : ℝ) : MeasurePreserving (tau t) μ μ :=
  measurePreserving_add_right μ (t:G)

def shift (t : ℝ) : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (tau t) (mp t)).toContinuousLinearMap
lemma trans (t : ℝ) (x : H) : (shift t x : G → ℂ) =ᵐ[μ] fun u => x (u+t) :=
  Lp.coeFn_compMeasurePreserving x (mp t)
lemma isometry (t : ℝ) (x : H) : ‖shift t x‖ = ‖x‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (tau t) (mp t)).norm_map x

theorem group_law (s t : ℝ) (x : H) : shift (s+t) x = shift s (shift t x) := by
  apply Lp.ext
  filter_upwards [trans (s+t) x,trans s (shift t x),
    (mp s).quasiMeasurePreserving.ae (trans t x)] with u h1 h2 h3
  change (shift t x) (u+s) = x (u+s+t) at h3
  rw [h1,h2,h3,AddCircle.coe_add,add_assoc]

theorem strong (x : H) : Continuous (fun t => shift t x) := by
  have ht : Continuous tau := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add (QuotientAddGroup.continuous_mk.comp continuous_fst)
  exact (show Continuous (fun _ : ℝ => x) from continuous_const).compMeasurePreservingLp
    ht mp (by norm_num)


theorem zero (x : H) : shift 0 x = x := by
  apply Lp.ext
  filter_upwards [trans 0 x] with u h
  simpa using h
#print axioms masked
#print axioms contract
#print axioms mp
#print axioms trans
#print axioms isometry
#print axioms group_law
#print axioms strong
#print axioms zero

theorem pyth (x : H) : ‖sensor x‖^2 + ‖sensor (shift (1/2) x)‖^2 = ‖x‖^2 := by
  have e : mask (shift (1/2) x) = shift (1/2) (x-mask x) := by
    apply Lp.ext
    filter_upwards [masked (shift (1/2) x),trans (1/2) x,trans (1/2) (x-mask x),
      (mp (1/2)).quasiMeasurePreserving.ae (Lp.coeFn_sub x (mask x)),
      (mp (1/2)).quasiMeasurePreserving.ae (masked x)] with u h1 h2 h3 h4 h5
    change (x-mask x) (u+((1/2:ℝ):G)) = x (u+((1/2:ℝ):G)) - mask x (u+((1/2:ℝ):G)) at h4
    change mask x (u+((1/2:ℝ):G)) = obsSet.indicator (x : G → ℂ) (u+((1/2:ℝ):G)) at h5
    rw [h1,h3,h4,h5]
    by_cases a : u ∈ obsSet
    · rw [indicator_of_mem a,h2,indicator_of_notMem (mt (swap u).mp (not_not.mpr a)),sub_zero]
    · rw [indicator_of_notMem a,indicator_of_mem ((swap u).mpr a),sub_self]
  have orth : ⟪mask x,x-mask x⟫_ℂ = 0 := by
    rw [L2.inner_def,← integral_zero G ℂ (μ:=μ)]
    apply integral_congr_ae
    filter_upwards [masked x,Lp.coeFn_sub x (mask x)] with u h k
    rw [k,Pi.sub_apply,h]
    by_cases a : u ∈ obsSet <;> simp [a]
  change ‖mask x‖^2 + ‖mask (shift (1/2) x)‖^2 = _
  rw [e,isometry,sq,sq,sq,← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth,
      add_sub_cancel]
#print axioms pyth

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


theorem period (x : H) : (∫ t in (0:ℝ)..1, readout x t) = 1/2*‖x‖^2 := by
  have e (t : ℝ) : readout x t + readout x (t+1/2) = ‖x‖^2 := by
    have a := pyth (shift t x)
    rw [isometry,← group_law,add_comm (1/2) t] at a
    exact a
  have ci := (regular x).intervalIntegrable 0 (1/2) (μ:=volume)
  have cj : IntervalIntegrable (fun t => readout x (t+1/2)) volume 0 (1/2) :=
    (show Continuous (fun t => readout x (t+1/2)) from
      (regular x).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have u := intervalIntegral.integral_add ci cj
  simp only [e,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    intervalIntegral.integral_comp_add_right (readout x) (1/2),zero_add,
    show (1/2:ℝ)+1/2 = 1 by norm_num] at u
  rw [intervalIntegral.integral_add_adjacent_intervals ci ((regular x).intervalIntegrable _ _)] at u
  exact u.symm
#print axioms regular
#print axioms mono
#print axioms upper
#print axioms period

theorem floor (x : H) {L : ℝ} (h : 1/2 < L) :
    (min L 1 - 1/2)*‖x‖^2 ≤ ∫ t in (0:ℝ)..L, readout x t := by
  have hl : 0 ≤ min L 1 := le_min (by linarith) zero_le_one
  apply le_trans _ (mono x le_rfl hl (min_le_left _ _))
  have cut := intervalIntegral.integral_add_adjacent_intervals
    ((regular x).intervalIntegrable 0 (min L 1) (μ:=volume)) ((regular x).intervalIntegrable _ 1)
  rw [period] at cut
  linarith [upper x (min_le_right L 1)]
#print axioms floor

theorem invisible {b : ℝ} (hb : 0 ≤ b) (lt : b < 1/2) :
    ∃ x : H, 0 < ‖x‖ ∧ ∀ t ∈ Icc 0 b, sensor (shift t x) = 0 := by
  let S := arc (b+1/2) 1
  have hm : MeasurableSet S := (arc_open _ _).measurableSet
  have hf : μ S ≠ ⊤ := measure_ne_top _ _
  let x : H := indicatorConstLp 2 hm hf (1:ℂ)
  refine ⟨x,?_,?_⟩
  · have hp : 0 < μ S := (arc_open _ _).measure_pos μ
      (Set.Nonempty.image _ (Set.nonempty_Ioo.mpr (by linarith)))
    unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _
  intro t ht
  change mask (shift t x) = 0
  apply Lp.ext
  have hx : (x : G → ℂ) =ᵐ[μ] S.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [masked (shift t x),trans t x,(mp t).quasiMeasurePreserving.ae hx,
    Lp.coeFn_zero ℂ 2 μ] with u hu hv hw hz
  change x (u+(t:G)) = S.indicator (fun _ => (1:ℂ)) (u+(t:G)) at hw
  rw [hu,hz]
  by_cases h : u ∈ obsSet
  · have p : u+(t:G) ∉ S := by
      obtain ⟨a,⟨l,v⟩,rfl⟩ := h
      rintro ⟨c,⟨w,d⟩,e⟩
      rw [← AddCircle.coe_add] at e
      have := inj ⟨by linarith,d⟩ ⟨by linarith [ht.1],by linarith [ht.2]⟩ e
      linarith [ht.2]
    rw [indicator_of_mem h,hv,hw,indicator_of_notMem p]
    rfl
  · rw [indicator_of_notMem h];rfl
#print axioms invisible

theorem missed {b : ℝ} (hb : 0 ≤ b) (lt : b < 1/2) :
    ∃ x : H, 0 < ‖x‖ ∧ (∫ t in (0:ℝ)..b, readout x t) = 0 := by
  obtain ⟨x,hx,off⟩ := invisible hb lt
  refine ⟨x,hx,?_⟩
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=0) (b:=b) (E:=ℝ) (μ:=volume))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb]
  intro t ht
  simp [readout,off t ht]
#print axioms missed

theorem obstruction {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ 1/2) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ ∫ t in (0:ℝ)..L, readout x t := by
  rintro ⟨a,ha,h⟩
  let b := max 0 (1/2-a/2)
  have hb : 0 ≤ b := le_max_left _ _
  have lt : b < 1/2 := max_lt (by norm_num) (by linarith)
  obtain ⟨x,hx,h0⟩ := missed hb lt
  have cut := intervalIntegral.integral_add_adjacent_intervals
    ((regular x).intervalIntegrable 0 b (μ:=volume)) ((regular x).intervalIntegrable b (1/2))
  rw [h0,zero_add] at cut
  have u := (h x).trans (mono x (le_refl 0) hl hu)
  rw [← cut] at u
  have g : 1/2-b < a := by linarith [show 1/2-a/2 ≤ b from le_max_right _ _]
  exact (mul_lt_mul_of_pos_right g (pow_pos hx 2)).not_ge (u.trans (upper x lt.le))

#print axioms obstruction

theorem parseval_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Type*} (b : HilbertBasis J ℂ E) (x : E) :
    HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  have eq (i : J) : (⟪x,b i⟫_ℂ * ⟪b i,x⟫_ℂ).re = ‖⟪b i,x⟫_ℂ‖^2 := by
    rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hs := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,eq,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] using hs

#print axioms parseval_real

def fixed := LinearMap.ker (sensor - ContinuousLinearMap.id ℂ H).toLinearMap

theorem mem_fixed (x : H) : x ∈ fixed ↔ sensor x = x := by
  change sensor x - x = 0 ↔ _
  exact sub_eq_zero
#print axioms mem_fixed

theorem proj (x : H) : sensor x ∈ fixed := by
  rw [mem_fixed]
  change mask (mask x) = mask x
  apply Lp.ext
  filter_upwards [masked (mask x),masked x] with u h k
  rw [h]
  by_cases a : u ∈ obsSet <;> simp [a,k]
#print axioms proj

theorem self (x y : H) : ⟪x,sensor y⟫_ℂ = ⟪sensor x,y⟫_ℂ := by
  change ⟪x,mask y⟫_ℂ = ⟪mask x,y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [masked x,masked y] with u h k
  rw [h,k]
  by_cases a : u ∈ obsSet <;> simp [a]
#print axioms self

theorem basis : ∃ (w : Set fixed), Countable w ∧ Nonempty (HilbertBasis w ℂ fixed) := by
  classical
  haveI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  haveI : SecondCountableTopology H := by infer_instance
  haveI : CompleteSpace fixed :=
    (show IsClosed (fixed : Set H) from (sensor - ContinuousLinearMap.id ℂ H).isClosed_ker).completeSpace_coe
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ fixed
  haveI : DiscreteTopology w := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro i
    have ct : Continuous (fun j : w => ⟪b i,b j⟫_ℂ) := by
      apply continuous_const.inner
      rw [hb]
      exact continuous_subtype_val
    have eq : ({i} : Set w) = {j | ⟪b i,b j⟫_ℂ ≠ 0} := by
      ext j
      simp [orthonormal_iff_ite.mp b.orthonormal,eq_comm]
    exact eq.symm ▸ isOpen_ne_fun ct continuous_const
  exact ⟨w,TopologicalSpace.separableSpace_iff_countable.mp inferInstance,⟨b⟩⟩
#print axioms basis

theorem coefficients {J : Type*} (b : HilbertBasis J ℂ fixed) (x : H) (t : ℝ) :
    HasSum (fun i => ‖⟪x,shift (-t) (b i : H)⟫_ℂ‖^2) (readout x t) := by
  have eq (i : J) : ‖⟪x,shift (-t) (b i : H)⟫_ℂ‖ =
      ‖⟪b i,(⟨sensor (shift t x),proj _⟩ : fixed)⟫_ℂ‖ := by
    let S : H →ₗᵢ[ℂ] H := ⟨(shift t).toLinearMap,isometry t⟩
    rw [← S.inner_map_map]
    change ‖⟪shift t x,shift t (shift (-t) (b i : H))⟫_ℂ‖ =
      ‖⟪(b i : H),sensor (shift t x)⟫_ℂ‖
    rw [← group_law,add_neg_cancel,zero,norm_inner_symm,self,(mem_fixed _).mp (b i).2]
  simp_rw [eq]
  exact parseval_real b _
#print axioms coefficients

theorem threshold {J : Type*} (b : HilbertBasis J ℂ fixed) (L : ℝ) (h : 0 ≤ L) :
    (∃ a : ℝ, 0 < a ∧ ∀ x : H,
      a*‖x‖^2 ≤ (∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,shift (-t) (b i : H)⟫_ℂ‖^2) ∧
      (∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,shift (-t) (b i : H)⟫_ℂ‖^2) ≤ L*‖x‖^2) ↔ 1/2 < L := by
  simp_rw [fun x t => (coefficients b x t).tsum_eq]
  constructor
  · rintro ⟨a,p,g⟩
    exact lt_of_not_ge fun k => obstruction h k ⟨a,p,fun x => (g x).1⟩
  · intro k
    exact ⟨min L 1 - 1/2,sub_pos.mpr (lt_min k (by norm_num)),
      fun x => ⟨floor x k,by simpa using upper x h⟩⟩
#print axioms threshold

end
end Sampling.HalfCircle
