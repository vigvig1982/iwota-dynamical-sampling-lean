import HalfCircle
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
open Sampling.HalfCircle
namespace Sampling.Branch
noncomputable section

abbrev F : HilbertBasis ℤ ℂ H := fourierBasis
abbrev coeff (x : H) (i : ℤ) := ⟪F i,x⟫_ℂ
def expi (a : ℝ) := Complex.exp (Complex.I * a)
theorem unit (a : ℝ) : ‖expi a‖ = 1 := by simp [expi,Complex.norm_exp]
#print axioms unit

def raw (d : ℤ → ℝ) (t : ℝ) (x : H) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun i => expi (t*d i) * coeff x i, by
    apply memℓp_gen
    simp only [norm_mul,unit,one_mul]
    simpa [coeff] using (parseval_real F x).summable⟩

def W (d : ℤ → ℝ) (t : ℝ) : H →ₗᵢ[ℂ] H where
  toFun x := F.repr.symm (raw d t x)
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply Subtype.ext;funext i
    change expi _ * ⟪_,x+y⟫_ℂ = expi _ * ⟪_,x⟫_ℂ + expi _ * ⟪_,y⟫_ℂ
    rw [inner_add_right,mul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply,← map_smul]
    congr 1
    apply Subtype.ext;funext i
    change expi _ * ⟪_,c • x⟫_ℂ = c * (expi _ * ⟪_,x⟫_ℂ)
    rw [inner_smul_right,mul_left_comm]
  norm_map' x := by
    let y := F.repr.symm (raw d t x)
    have e (i : ℤ) : ‖⟪F i,y⟫_ℂ‖ = ‖⟪F i,x⟫_ℂ‖ := by
      rw [← HilbertBasis.repr_apply_apply]
      unfold y
      rw [LinearIsometryEquiv.apply_symm_apply]
      change ‖expi _ * coeff x i‖ = _
      rw [norm_mul,unit,one_mul]
    have h := (parseval_real F y).tsum_eq
    simp_rw [e] at h
    rw [(parseval_real F x).tsum_eq] at h
    change ‖y‖ = _
    nlinarith [norm_nonneg x,norm_nonneg y]

theorem diagonal (d : ℤ → ℝ) (t : ℝ) (x : H) (i : ℤ) :
    coeff (W d t x) i = expi (t*d i) * coeff x i := by
  change ⟪F i,F.repr.symm (raw d t x)⟫_ℂ = _
  rw [← HilbertBasis.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl
#print axioms diagonal

theorem ext {x y : H} (h : ∀ i, coeff x i = coeff y i) : x = y := by
  apply F.repr.injective
  apply Subtype.ext;funext i
  change F.repr x i = F.repr y i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact h i
#print axioms ext

theorem sum_expi (a b : ℝ) : expi (a+b) = expi a * expi b := by
  rw [expi,Complex.ofReal_add,mul_add,Complex.exp_add];rfl
#print axioms sum_expi

theorem increment (a : ℝ) : ‖expi a - 1‖ ≤ |a| := by
  rw [expi,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h : |Real.sin (a/2)| ≤ |a/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith
#print axioms increment

theorem harmonic (t : ℝ) (i : ℤ) :
    shift t (F i) = expi (t*(2*Real.pi*i)) • F i := by
  apply Lp.ext
  have e : (F i : G → ℂ) =ᵐ[μ] fourier i := by
    unfold F; rw [coe_fourierBasis]; exact coeFn_fourierLp 2 i
  filter_upwards [trans t (F i),e,(mp t).quasiMeasurePreserving.ae e,
    Lp.coeFn_smul (expi (t*(2*Real.pi*i))) (F i)] with u h k r s
  change F i (u+(t:G)) = fourier i (u+(t:G)) at r
  rw [s,Pi.smul_apply,k,h,r,smul_eq_mul]
  obtain ⟨a,_,rfl⟩ := AddCircle.eq_coe_Ico u
  rw [← AddCircle.coe_add,fourier_coe_apply,fourier_coe_apply,expi,← Complex.exp_add]
  congr 1
  push_cast
  ring
#print axioms harmonic

theorem shift_coeff (t : ℝ) (x : H) (i : ℤ) :
    coeff (shift (-t) x) i = expi (t*(-2*Real.pi*i))*coeff x i := by
  let S : H →ₗᵢ[ℂ] H := ⟨(shift t).toLinearMap,isometry t⟩
  unfold coeff
  rw [← S.inner_map_map]
  change ⟪shift t (F i),shift t (shift (-t) x)⟫_ℂ = _
  rw [← group_law,add_neg_cancel,zero,harmonic,inner_smul_left]
  simp only [expi,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring_nf
#print axioms shift_coeff

def V (d : ℤ → ℝ) (t : ℝ) : H →L[ℂ] H :=
  (W d t).toContinuousLinearMap.comp (shift (-t))

def angle (d : ℤ → ℝ) (i : ℤ) := d i - 2*Real.pi*i
theorem branch (d : ℤ → ℝ) (t : ℝ) (x : H) (i : ℤ) :
    coeff (V d t x) i = expi (t*angle d i)*coeff x i := by
  change coeff (W d t (shift (-t) x)) i = _
  rw [diagonal,shift_coeff,← mul_assoc,← sum_expi]
  unfold angle; congr 2;ring
#print axioms branch

theorem group (d : ℤ → ℝ) (s t : ℝ) (x : H) :
    V d (s+t) x = V d s (V d t x) := by
  apply ext;intro i
  rw [branch,branch,branch,add_mul,sum_expi,mul_assoc]
#print axioms group

theorem identity (d : ℤ → ℝ) (x : H) : V d 0 x = x := by
  apply ext;intro i
  rw [branch];simp [expi]
#print axioms identity

theorem iso (d : ℤ → ℝ) (t : ℝ) (x : H) : ‖V d t x‖ = ‖x‖ :=
  ((W d t).norm_map _).trans (isometry _ _)
#print axioms iso

theorem spectrum (d : ℤ → ℝ) (x : H) (i : ℤ) :
    coeff (V d 1 x) i = expi (d i)*coeff x i := by
  have e : shift (-1) x = x := by
    apply Lp.ext
    filter_upwards [trans (-1) x] with u h
    rw [h,AddCircle.coe_neg,AddCircle.coe_period,neg_zero,add_zero]
  change coeff (W d 1 (shift (-1) x)) i = _
  rw [e,diagonal,one_mul]
#print axioms spectrum

structure Small (d : ℤ → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  small : ∀ i, d i < 1/8
  inj : Function.Injective d
  decays : Tendsto d cofinite (𝓝 0)

theorem choose : ∃ d, Small d := by
  let d : ℤ → ℝ := fun i => 1 / (9 + (Encodable.encode i:ℝ))
  refine ⟨d,fun i => by unfold d;positivity,?_,?_,?_⟩
  · intro i;unfold d
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) (Encodable.encode i)]
  · intro i j h
    unfold d at h
    simp only [one_div,inv_inj,add_right_inj,Nat.cast_inj] at h
    exact Encodable.encode_injective h
  · have s : Tendsto (@Encodable.encode ℤ _) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact Encodable.encode_injective.tendsto_cofinite
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.comp s))
#print axioms choose

variable {d : ℤ → ℝ} (h : Small d)
include h in
theorem simple : Function.Injective (fun i => expi (d i)) := by
  intro i j e
  have p (k) : (Complex.I * (d k:ℂ)).im = d k := by simp
  have l (k) : -Real.pi < (Complex.I * (d k:ℂ)).im := by rw [p];linarith [h.pos k,Real.pi_pos]
  have u (k) : (Complex.I * (d k:ℂ)).im ≤ Real.pi := by rw [p];linarith [h.small k,Real.two_le_pi]
  have b := (Complex.exp_inj_of_neg_pi_lt_of_le_pi (l i) (u i) (l j) (u j)) e
  exact h.inj (by simpa [p] using congrArg Complex.im b)
#print axioms simple

include h in
theorem eigenline (j : ℤ) (x : H) :
    V d 1 x = expi (d j) • x ↔ x = coeff x j • F j := by
  have e (i) : coeff (V d 1 x) i = expi (d i)*coeff x i := spectrum d x i
  constructor
  · intro p
    apply ext; intro i
    change _ = ⟪_,_⟫_ℂ
    rw [inner_smul_right,orthonormal_iff_ite.mp F.orthonormal]
    split_ifs with k
    · rw [k,mul_one]
    · have a := e i
      rw [p] at a
      change ⟪F i,_⟫_ℂ = _ at a
      rw [inner_smul_right] at a
      rw [mul_zero]
      exact (mul_eq_zero.mp (show (expi (d j)-expi (d i))*coeff x i = 0 by
        rw [sub_mul];exact sub_eq_zero.mpr a)).resolve_left
        (sub_ne_zero.mpr (fun u => k (simple h u.symm)))
  · intro p
    apply ext;intro i
    rw [e]
    change _ = ⟪F i,_⟫_ℂ
    rw [inner_smul_right]
    by_cases k : i=j
    · subst i;rfl
    · have z : coeff x i = 0 := by
        conv_lhs => arg 1; rw [p]
        simp only [coeff,inner_smul_right,orthonormal_iff_ite.mp F.orthonormal,if_neg k,mul_zero]
      change _ = _ * coeff x i
      rw [z,mul_zero,mul_zero]
#print axioms eigenline

include h in
theorem unbounded (b : ℝ) : ∃ i, angle d i < b := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/8-b)/(2*Real.pi))
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.pi)] at hk
  refine ⟨k,?_⟩
  unfold angle;push_cast
  linarith [h.small (k:ℤ)]
#print axioms unbounded

def loss (d : ℤ → ℝ) (x : H) := ∑' i, d i ^ 2 * ‖coeff x i‖^2

include h in
theorem cost (x : H) :
    Summable (fun i => d i ^ 2 * ‖coeff x i‖^2) ∧ loss d x ≤ (1/8)^2 * ‖x‖^2 := by
  have s : HasSum (fun i => (1/8:ℝ)^2 * ‖coeff x i‖^2) ((1/8:ℝ)^2 * ‖x‖^2) :=
    (parseval_real F x).mul_left _
  have b (i) : d i ^ 2 * ‖coeff x i‖^2 ≤ (1/8)^2 * ‖coeff x i‖^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.pos i).le (h.small i).le 2) (sq_nonneg _)
  have u := Summable.of_nonneg_of_le (fun i => by positivity) b s.summable
  exact ⟨u,(u.tsum_le_tsum b s.summable).trans s.tsum_eq.le⟩
#print axioms cost

include h in
theorem deviation (t : ℝ) (x : H) :
    ‖V d t x - shift (-t) x‖^2 ≤ t^2 * loss d x := by
  let y := V d t x - shift (-t) x
  have b (i) : ‖coeff y i‖^2 ≤ t^2 * (d i ^ 2 * ‖coeff x i‖^2) := by
    have a : coeff y i = (expi (t*d i)-1) * coeff (shift (-t) x) i := by
      change ⟪F i,W d t (shift (-t) x) - shift (-t) x⟫_ℂ = _
      rw [inner_sub_right,sub_mul,one_mul,← diagonal]
    rw [a,shift_coeff,norm_mul,norm_mul,unit,one_mul,mul_pow,← mul_assoc,← mul_pow t (d i),← sq_abs (t*d i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (increment _) 2) (sq_nonneg _)
  have k := (parseval_real F y).summable.tsum_le_tsum b ((cost h x).1.mul_left (t^2))
  rw [(parseval_real F y).tsum_eq,tsum_mul_left] at k
  exact k
#print axioms deviation

include h in
theorem continuous (x : H) : Continuous (fun t => V d t x) := by
  have lim : Tendsto (fun t => V d t x - shift (-t) x) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have s : Tendsto (fun t => t^2 * loss d x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t^2 * loss d x) by fun_prop).tendsto 0
    have f := squeeze_zero (fun _ => sq_nonneg _) (fun t => deviation h t x) s
    simpa using f.sqrt
  have r := lim.add (((strong x).comp continuous_neg).tendsto 0)
  simp only [Function.comp_apply,neg_zero,zero,zero_add,sub_add_cancel] at r
  apply continuous_iff_continuousAt.mpr
  intro t
  have a : Tendsto (fun u : ℝ => u-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun u : ℝ => u-t) by fun_prop).tendsto t
  have q := ((V d t).continuous.tendsto x).comp (r.comp a)
  simpa only [Function.comp_def,← group,add_sub_cancel] using q
#print axioms continuous

def reading (d : ℤ → ℝ) (x : H) (s : ℝ) := ‖sensor (V d (-s) x)‖^2

include h in
theorem regularity (x : H) : Continuous (reading d x) :=
  (sensor.continuous.comp ((continuous h x).comp continuous_neg)).norm.pow 2
#print axioms regularity

include h in
theorem sensor_error (x : H) (s : ℝ) :
    ‖sensor (V d (-s) x) - sensor (shift s x)‖^2 ≤ s^2 * loss d x := by
  rw [← map_sub]
  apply (pow_le_pow_left₀ (norm_nonneg _) (contract _) 2).trans
  simpa only [neg_neg,neg_sq] using deviation h (-s) x
#print axioms sensor_error

include h in
theorem long (x : H) :
    (1/5)*‖x‖^2 ≤ (∫ t in (0:ℝ)..1, reading d x t) ∧
      (∫ t in (0:ℝ)..1, reading d x t) ≤ ‖x‖^2 := by
  have c := (regularity h x).intervalIntegrable 0 1 (μ:=volume)
  constructor
  · have j : (∫ t in (0:ℝ)..1, readout x t) ≤
        ∫ t in (0:ℝ)..1, 2 * reading d x t + 2 * ((1/8)^2 * ‖x‖^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((regular x).intervalIntegrable _ _) ((c.const_mul 2).add intervalIntegrable_const)
      intro t ht
      have f := (sensor_error h x t).trans
        ((mul_le_mul_of_nonneg_left (cost h x).2 (sq_nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) (by nlinarith [ht.1,ht.2] : t^2 ≤ 1)))
      let a := sensor (V d (-t) x)
      let b := sensor (shift t x)
      change ‖b‖^2 ≤ 2 * ‖a‖^2 + _
      change ‖a-b‖^2 ≤ _ at f
      have u : ‖b‖ ≤ ‖a‖ + ‖a-b‖ := by simpa using norm_sub_le a (a-b)
      nlinarith [sq_nonneg (‖a‖-‖a-b‖),pow_le_pow_left₀ (norm_nonneg _) u 2]
    rw [period,intervalIntegral.integral_add (c.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at j
    nlinarith [sq_nonneg ‖x‖]
  · have j : (∫ t in (0:ℝ)..1, reading d x t) ≤ ∫ _ in (0:ℝ)..1, ‖x‖^2 := by
      apply intervalIntegral.integral_mono_on zero_le_one c intervalIntegrable_const
      intro t _
      exact pow_le_pow_left₀ (norm_nonneg _) ((contract _).trans (iso d (-t) x).le) 2
    simpa using j
#print axioms long

theorem point_unit (i : ℤ) (u : G) : ‖fourier i u‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _
#print axioms point_unit

theorem product (n : ℤ) (x : H) : MemLp (fun u => fourier n u * x u) 2 μ := by
  apply (Lp.memLp x).norm.mono'
  · exact (fourier n).continuous.aestronglyMeasurable.mul (Lp.memLp x).1
  · exact Eventually.of_forall (fun u => by simp only [norm_mul,point_unit,one_mul,le_refl])
#print axioms product

def modulate (n : ℤ) (x : H) : H := (product n x).toLp _

theorem product_ae (n : ℤ) (x : H) :
    (modulate n x : G → ℂ) =ᵐ[μ] (fun u => fourier n u * x u) := MemLp.coeFn_toLp _
#print axioms product_ae

theorem shifted (n : ℤ) (x : H) (i : ℤ) :
    coeff (modulate n x) (i+n) = coeff x i := by
  have e (j : ℤ) : (F j : G → ℂ) =ᵐ[μ] fourier j := by
    unfold F; rw [coe_fourierBasis];exact coeFn_fourierLp 2 j
  unfold coeff
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e (i+n),e i,product_ae n x] with u a b c
  rw [a,b,c,fourier_add,mul_comm (fourier i u)]
  change ⟪fourier n u • fourier i u,fourier n u • x u⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj _) _,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,point_unit]
  simp
#print axioms shifted

theorem mod_norm (n : ℤ) (x : H) : ‖modulate n x‖ = ‖x‖ := by
  have e : ∀ᵐ u ∂μ, ‖modulate n x u‖ = ‖x u‖ := by
    filter_upwards [product_ae n x] with u a
    rw [a,norm_mul,point_unit,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (e.mono fun _ a => a.le))
    (Lp.norm_le_norm_of_ae_le (e.mono fun _ a => a.ge))
#print axioms mod_norm

theorem mod_zero (n : ℤ) (x : H) (t : ℝ) (off : sensor (shift t x) = 0) :
    sensor (shift t (modulate n x)) = 0 := by
  change mask (shift t x) = 0 at off
  change mask (shift t (modulate n x)) = 0
  apply Lp.ext
  filter_upwards [masked (shift t x),masked (shift t (modulate n x)),trans t x,
    trans t (modulate n x),(mp t).quasiMeasurePreserving.ae (product_ae n x),
    Lp.coeFn_zero ℂ 2 μ] with u a b c k e z
  change modulate n x (u+(t:G)) = fourier n (u+(t:G)) * x (u+(t:G)) at e
  rw [off,z] at a
  rw [b,z]
  by_cases h : u ∈ obsSet
  · rw [indicator_of_mem h,c] at a
    rw [indicator_of_mem h,k,e,← a]
    exact mul_zero _
  · rw [indicator_of_notMem h];rfl
#print axioms mod_zero

include h in
theorem decay (x : H) : Tendsto (fun n => loss d (modulate n x)) cofinite (𝓝 0) := by
  let p := fun n i => d (i+n)^2 * ‖coeff x i‖^2
  have eq (n) : loss d (modulate n x) = ∑' i, p n i := by
    unfold loss
    rw [← (Equiv.addRight n).tsum_eq]
    simp only [Equiv.coe_addRight,shifted,p]
  have r : Tendsto (fun n => ∑' i, p n i) cofinite (𝓝 (∑' _i : ℤ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (f:=p) (g:=fun _ => (0:ℝ))
      (parseval_real F x).summable
    · intro i
      have a := h.decays.comp (Equiv.addLeft i).injective.tendsto_cofinite
      simpa only [Equiv.coe_addLeft,Function.comp_def,zero_pow (by decide : 2 ≠ 0),zero_mul,p]
        using (a.pow 2).mul_const (‖coeff x i‖^2)
    · refine Eventually.of_forall (fun n i => ?_)
      have q : d (i+n)^2 ≤ 1 := by nlinarith [h.pos (i+n),h.small (i+n)]
      unfold p
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) q
  simp_rw [eq]
  simpa only [tsum_zero] using r
#print axioms decay

include h in
theorem short {L : ℝ} (p : 0 ≤ L) (l : L < 1/2) :
    ¬∃ a : ℝ, 0 < a ∧ ∀ x, a*‖x‖^2 ≤ ∫ s in (0:ℝ)..L, reading d x s := by
  rintro ⟨a,ha,b⟩
  obtain ⟨x,hx,off⟩ := invisible p l
  have lim : Tendsto (fun n => L^3 * loss d (modulate n x)) cofinite (𝓝 0) := by
    simpa using (decay h x).const_mul (L^3)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < a*‖x‖^2 by positivity))).exists
  let y := modulate n x
  have g : (∫ s in (0:ℝ)..L, reading d y s) ≤ ∫ _ in (0:ℝ)..L, L^2 * loss d y := by
    apply intervalIntegral.integral_mono_on p
      ((regularity h y).intervalIntegrable _ _) intervalIntegrable_const
    intro t ht
    have f := sensor_error h y t
    rw [mod_zero n x t (off t ht),sub_zero] at f
    exact f.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2)
      (tsum_nonneg fun _ => by positivity))
  have w := (b y).trans g
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mod_norm] at w
  unfold y at w
  linarith
#print axioms short

include h in
theorem measurable_angles :
    ∃ b : ℂ → ℝ, Measurable b ∧ b 1 = 0 ∧
      (∀ j, b (expi (d j)) = angle d j) ∧
      (∀ j, expi (b (expi (d j))) = expi (d j)) ∧
      ∀ c : ℝ, ∃ z : ℂ, b z < c := by
  classical
  let f := fun j => expi (d j)
  let b := fun z => if z ∈ range f then angle d (Function.invFun f z) else 0
  have g (j) : b (f j) = angle d j := by
    unfold b
    rw [if_pos (mem_range_self _),Function.leftInverse_invFun (simple h) j]
  have count := Set.countable_range f
  have no : (1:ℂ) ∉ range f := by
    rintro ⟨j,hj⟩
    have a : -Real.pi < (Complex.I * (d j:ℂ)).im := by simp;linarith [h.pos j,Real.pi_pos]
    have u : (Complex.I * (d j:ℂ)).im ≤ Real.pi := by simp;linarith [h.small j,Real.two_le_pi]
    have p := Complex.exp_inj_of_neg_pi_lt_of_le_pi a u
      (show -Real.pi < (0:ℂ).im by simp [Real.pi_pos])
      (show (0:ℂ).im ≤ Real.pi by simp [Real.pi_pos.le]) (hj.trans Complex.exp_zero.symm)
    have q : d j = 0 := by simpa using congrArg Complex.im p
    exact (h.pos j).ne' q
  refine ⟨b,?_,if_neg no,g,?_,?_⟩
  · intro s _
    by_cases hs : (0:ℝ) ∈ s
    · apply MeasurableSet.of_compl
      apply (count.mono _).measurableSet
      intro z hz
      by_contra ne
      exact hz (show b z ∈ s by simpa only [b, if_neg ne] using hs)
    · apply (count.mono _).measurableSet
      intro z hz
      by_contra ne
      exact hs (by simpa only [b,if_neg ne] using (show b z ∈ s from hz))
  · intro j
    change expi (b (f j)) = _
    rw [g]
    have p := (branch d 1 (F j) j).symm.trans (spectrum d (F j) j)
    have k : coeff (F j) j = 1 := by unfold coeff;rw [orthonormal_iff_ite.mp F.orthonormal,if_pos rfl]
    simpa only [k,mul_one,one_mul] using p
  · intro c
    obtain ⟨i,hi⟩ := unbounded h c
    exact ⟨f i,by rw [g];exact hi⟩
#print axioms measurable_angles

theorem sensors (d : ℤ → ℝ) {J : Type*} (b : HilbertBasis J ℂ fixed) (x : H) (t : ℝ) :
    HasSum (fun i => ‖⟪x,V d t (b i : H)⟫_ℂ‖^2) (reading d x t) := by
  have a := coefficients b (V d (-t) x) 0
  have eq (i : J) : ‖⟪x,V d t (b i : H)⟫_ℂ‖ = ‖⟪V d (-t) x,(b i : H)⟫_ℂ‖ := by
    let S : H →ₗᵢ[ℂ] H := ⟨(V d (-t)).toLinearMap,iso d (-t)⟩
    rw [← S.inner_map_map]
    change ‖⟪V d (-t) x,V d (-t) (V d t (b i : H))⟫_ℂ‖ = _
    rw [← group,neg_add_cancel,identity]
  simp_rw [eq]
  simpa only [neg_zero,zero,readout,reading] using a
#print axioms sensors

include h in
theorem counterexample {J : Type*} (b : HilbertBasis J ℂ fixed) :
    (∀ x : H, (1/5)*‖x‖^2 ≤
      (∫ t in (0:ℝ)..1, ∑' i, ‖⟪x,V d t (b i : H)⟫_ℂ‖^2) ∧
      (∫ t in (0:ℝ)..1, ∑' i, ‖⟪x,V d t (b i : H)⟫_ℂ‖^2) ≤ ‖x‖^2) ∧
    (∀ L : ℝ, 0 < L → L < 1/2 → ¬ ∃ a : ℝ, 0 < a ∧ ∀ x : H, a*‖x‖^2 ≤
      ∫ t in (0:ℝ)..L, ∑' i, ‖⟪x,V d t (b i : H)⟫_ℂ‖^2) := by
  simp_rw [fun x t => (sensors d b x t).tsum_eq]
  exact ⟨long h,fun _ p l => short h p.le l⟩
#print axioms counterexample

end
end Sampling.Branch
