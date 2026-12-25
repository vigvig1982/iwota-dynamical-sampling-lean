import Strong
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory
open scoped NNReal
open Sampling.ComplexFlow
namespace Sampling.Duhamel
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {T : ComplexFlow.Evolution X} (h : ComplexFlow.IsFlow T)
  (K : X →L[ℂ] X)

include h in
theorem joint : Continuous (fun p : ℝ≥0 × X => T p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let L := p.1+1
  let S := fun t : ℝ≥0 => T (min t L)
  have orb (x : X) : Continuous (fun t => S t x) := (h.orbit x).comp (continuous_id.min continuous_const)
  have pt (x : X) : ∃ M : ℝ, ∀ t, ‖S t x‖ ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn
      ((h.orbit x).norm.continuousOn (s:=Icc 0 L))).bddAbove
    exact ⟨M, fun t => hM ⟨min t L,⟨zero_le _,min_le_right _ _⟩,rfl⟩⟩
  obtain ⟨M,hM⟩ := banach_steinhaus (g:=S) pt
  have localS : ContinuousAt (fun q : ℝ≥0 × X => S q.1 q.2) p := by
    have a : Tendsto (fun q : ℝ≥0 × X => M * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using ((continuous_const.mul (continuous_snd.sub continuous_const).norm :
        Continuous (fun q : ℝ≥0 × X => M*‖q.2-p.2‖)).tendsto p)
    have c : Tendsto (fun q : ℝ≥0 × X => ‖S q.1 p.2 - S p.1 p.2‖) (𝓝 p) (𝓝 0) := by
      simpa using ((((orb p.2).comp continuous_fst).sub continuous_const).norm :
        Continuous (fun q : ℝ≥0 × X => ‖S q.1 p.2-S p.1 p.2‖)).tendsto p
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have high : Tendsto (fun q : ℝ≥0 × X => M * ‖q.2-p.2‖ + ‖S q.1 p.2-S p.1 p.2‖)
        (𝓝 p) (𝓝 0) := by simpa using a.add c
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ high
    intro q
    apply (norm_sub_le_norm_sub_add_norm_sub _ (S q.1 p.2) _).trans
    rw [← map_sub]
    exact add_le_add (((S q.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) le_rfl
  apply localS.congr
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show p.1 < L by simp [L]))] with q hq
  simp only [S,min_eq_left hq.le]
#print axioms joint

def term (T : ComplexFlow.Evolution X) (t : ℝ≥0) (x : X) (s : ℝ) :=
  T (Real.toNNReal (t-s)) (K (T s.toNNReal x))

include h in
theorem integrand {P : Type*} [TopologicalSpace P] {u : P → ℝ≥0}
    {v : P → X} {s : P → ℝ} (hu : Continuous u) (hv : Continuous v) (hs : Continuous s) :
    Continuous fun p => term K T (u p) (v p) (s p) :=
  (joint h).comp ((continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp hu).sub hs)).prodMk
    (K.continuous.comp ((joint h).comp ((continuous_real_toNNReal.comp hs).prodMk hv))))
#print axioms integrand

include h in
theorem ci (t : ℝ≥0) (x : X) (a b : ℝ) :
    IntervalIntegrable (term K T t x) volume a b :=
  (integrand h K continuous_const continuous_const continuous_id).intervalIntegrable _ _
#print axioms ci

def kick (T : ComplexFlow.Evolution X) (h : ComplexFlow.IsFlow T) (K : X →L[ℂ] X) (t : ℝ≥0) : X →L[ℂ] X where
  toFun x := ∫ s in (0:ℝ)..(t:ℝ), term K T t x s
  map_add' x y := by
    have e : term K T t (x+y) = term K T t x + term K T t y := by
      ext s;simp [term]
    rw [e]
    exact intervalIntegral.integral_add (ci h K _ _ _ _) (ci h K _ _ _ _)
  map_smul' c x := by
    simp only [term,map_smul,RingHom.id_apply]
    rw [intervalIntegral.integral_smul]
  cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x s => term K T t x s) (integrand h K continuous_const continuous_fst continuous_snd) _ _

include h in
theorem orbit (x : X) : Continuous fun t => kick T h K t x :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t s => term K T t x s) (integrand h K continuous_fst continuous_const continuous_snd)
    NNReal.continuous_coe
#print axioms orbit

def U (T : ComplexFlow.Evolution X) (h : ComplexFlow.IsFlow T) (K : X →L[ℂ] X) : ComplexFlow.Evolution X :=
  fun t => T t + kick T h K t

theorem formula (t : ℝ≥0) (x : X) :
    kick T h K t x = ∫ s in (0:ℝ)..(t:ℝ), term K T t x s := rfl
#print axioms formula

theorem cocycle (s t : ℝ≥0) (x : X) :
    kick T h K (s+t) x = T s (kick T h K t x) + kick T h K s (T t x) := by
  simp only [formula]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci h K (s+t) x 0 t)
    (ci h K _ _ _ _),← (T s).intervalIntegral_comp_comm (ci h K t x 0 t)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.coe_nonneg]
    intro r hr
    dsimp only [term]
    rw [← h.law]
    congr 2
    ext
    rw [NNReal.coe_add,NNReal.coe_add,Real.coe_toNNReal',max_eq_left (show 0 ≤ (s:ℝ) + t - r by linarith [s.coe_nonneg,hr.2]),
      Real.coe_toNNReal',max_eq_left (sub_nonneg.mpr hr.2)]
    ring
  · have tr := intervalIntegral.integral_comp_add_right (a:=0) (b:=(s:ℝ))
      (term K T (s+t) x) (t:ℝ)
    rw [zero_add] at tr
    rw [NNReal.coe_add,← tr]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le s.coe_nonneg]
    intro r hr
    dsimp only [term]
    rw [NNReal.coe_add,show (s:ℝ)+t-(r+t) = s-r by ring,
      Real.toNNReal_add hr.1 t.coe_nonneg,Real.toNNReal_coe,h.law]
#print axioms cocycle

variable (nil : ∀ t x, K (T t (K x)) = 0)
include nil in
theorem after (t : ℝ≥0) (x : X) : K (kick T h K t x) = 0 := by
  rw [formula,← K.intervalIntegral_comp_comm (ci h K t x _ _)]
  simp only [term,nil,intervalIntegral.integral_zero]
#print axioms after

include nil in
theorem before (t : ℝ≥0) (x : X) : kick T h K t (K x) = 0 := by
  rw [formula]
  simp only [term,nil,map_zero,intervalIntegral.integral_zero]
#print axioms before

include nil in
theorem square (s t : ℝ≥0) (x : X) : kick T h K s (kick T h K t x) = 0 := by
  rw [formula h K t,← (kick T h K s).intervalIntegral_comp_comm (ci h K t x _ _)]
  have z (a : ℝ≥0) (u : X) : kick T h K s (T a (K u)) = 0 := by
    rw [formula]
    simp only [term,← h.law,nil,map_zero,intervalIntegral.integral_zero]
  simp only [term,z,intervalIntegral.integral_zero]
#print axioms square

include nil in
theorem semigroup : ComplexFlow.IsFlow (U T h K) := by
  constructor
  · intro x
    simp only [U,ContinuousLinearMap.add_apply,h.init,formula,NNReal.coe_zero,
      intervalIntegral.integral_same,add_zero]
  · intro s t x
    simp only [U,ContinuousLinearMap.add_apply,h.law,cocycle,map_add,square h K nil,add_zero,add_assoc]
    abel
  · intro x
    exact (h.orbit x).add (orbit h K x)
#print axioms semigroup

include nil in
theorem both (t : ℝ≥0) (x : X) :
    (U T h K t x - T t x =
      ∫ s in (0:ℝ)..(t:ℝ), U T h K (Real.toNNReal (t-s)) (K (T s.toNNReal x))) ∧
    (U T h K t x - T t x =
      ∫ s in (0:ℝ)..(t:ℝ), T (Real.toNNReal (t-s)) (K (U T h K s.toNNReal x))) := by
  simp only [U,ContinuousLinearMap.add_apply,add_sub_cancel_left,before h K nil,
    map_add,after h K nil,add_zero,and_self]
  rfl
#print axioms both

theorem slope (x : X) :
    Tendsto (fun t : ℝ≥0 => ((t:ℝ):ℂ)⁻¹ • kick T h K t x) (𝓝[>] 0) (𝓝 (K x)) := by
  let g := fun (t : ℝ≥0) (r : ℝ) => term K T t x (r*t)
  have c : Continuous fun t => ∫ r in (0:ℝ)..1, g t r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=g) (integrand h K continuous_fst continuous_const
        (continuous_snd.mul (NNReal.continuous_coe.comp continuous_fst))) _ _
  have a : (∫ r in (0:ℝ)..1, g 0 r) = K x := by simp [g,term,h.init]
  refine (show Tendsto (fun t => ∫ r in (0:ℝ)..1, g t r) (𝓝[>] 0) (𝓝 (K x))
    from a ▸ (c.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : (t:ℝ) ≠ 0 := ne_of_gt ht
  change (∫ r in (0:ℝ)..1, term K T t x (r*(t:ℝ))) = _
  rw [intervalIntegral.integral_comp_mul_right _ p,zero_mul,one_mul,formula,
    ← Complex.ofReal_inv,Complex.coe_smul]
#print axioms slope

theorem graph (x v : X) :
    (x,v+K x) ∈ ComplexFlow.graphOn (U T h K) univ ↔
      (x,v) ∈ ComplexFlow.graphOn T univ := by
  simp only [ComplexFlow.graphOn,Set.mem_setOf_eq,inter_univ,U,ContinuousLinearMap.add_apply]
  constructor
  · intro d
    have u := d.sub (slope h K x)
    simp only [add_sub_cancel_right,← smul_sub,show ∀ a b c : X, a+b-c-b=a-c by
      intros;abel] at u
    exact u
  · intro d
    have u := d.add (slope h K x)
    simp only [← smul_add,sub_add_eq_add_sub] at u
    exact u
#print axioms graph

theorem changed {x : X} (hx : K x ≠ 0) : U T h K ≠ T := by
  intro eq
  have eq0 (t) : kick T h K t x = 0 := by
    have a : T t x + kick T h K t x = T t x := congrArg (fun A : ComplexFlow.Evolution X => A t x) eq
    exact add_left_cancel (a.trans (add_zero _).symm)
  have d := slope h K x
  simp only [eq0,smul_zero] at d
  exact hx (tendsto_nhds_unique d tendsto_const_nhds)
#print axioms changed

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (C : X →L[ℂ] Y) (D : Set X)

include nil in
theorem same (blind : (∀ s, ∀ d ∈ D, K (T s d) = 0) ∨ (∀ s x, C (T s (K x)) = 0)) :
    ∀ t, ∀ d ∈ D, C (U T h K t d) = C (T t d) := by
  intro t d hd
  rw [← sub_eq_zero,← map_sub]
  rcases blind with a|b
  · rw [(both h K nil t d).1]
    simp only [a _ d hd,map_zero,intervalIntegral.integral_zero]
  · have p := ci h K t d 0 t
    change C (T t d + kick T h K t d - T t d) = 0
    rw [add_sub_cancel_left,formula,← C.intervalIntegral_comp_comm p]
    simp only [term,b,intervalIntegral.integral_zero]
#print axioms same

theorem invisible_perturbation (f : X →L[ℂ] ℂ) (x y : X) (fx : f x ≠ 0) (ny : y ≠ 0)
    (zero : ∀ t, f (T t y) = 0)
    (hidden : (∀ s, ∀ d ∈ D, f (T s d) = 0) ∨ (∀ s, C (T s y) = 0)) :
    let P := f.smulRight y
    ComplexFlow.IsFlow (U T h P) ∧ U T h P ≠ T ∧
      (∀ t, ∀ d ∈ D, C (U T h P t d) = C (T t d)) ∧
      (∀ a b, (a,b + P a) ∈ ComplexFlow.graphOn (U T h P) univ ↔
          (a,b) ∈ ComplexFlow.graphOn T univ) := by
  let P := f.smulRight y
  have p (w : X) : P w = f w • y := rfl
  have n (s : ℝ≥0) (w : X) : P (T s (P w)) = 0 := by
    rw [p,p,map_smul,map_smul,zero,smul_zero,zero_smul]
  have k : P x ≠ 0 := by rw [p];exact smul_ne_zero fx ny
  refine ⟨semigroup h P n,changed h P k,same h P n C D ?_,graph h P⟩
  rcases hidden with a|b
  · left;intro s d hd;rw [p,a s d hd,zero_smul]
  · right;intro s w;rw [p,map_smul,map_smul,b,smul_zero]
#print axioms invisible_perturbation

def scale (T : ComplexFlow.Evolution X) : ComplexFlow.Evolution X :=
  fun t => (Real.exp t:ℂ) • T t

omit [CompleteSpace X] in
include h in
theorem scaled : ComplexFlow.IsFlow (scale T) := by
  constructor
  · intro x;simp [scale,h.init]
  · intro a b x
    simp only [scale,ContinuousLinearMap.smul_apply,NNReal.coe_add,Real.exp_add,
      Complex.ofReal_mul,h.law,map_smul,mul_smul]
    exact smul_comm _ _ _
  · intro x
    exact ((Complex.continuous_ofReal.comp NNReal.continuous_coe.rexp).smul (h.orbit x))
#print axioms scaled

omit [CompleteSpace X] in
include h in
theorem different (x : X) (hx : x ≠ 0) : scale T ≠ T := by
  intro he
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ≥0), T t x ≠ 0 :=
    ((h.orbit x).continuousWithinAt).eventually (isOpen_ne.mem_nhds (by change T 0 x ≠ 0; rwa [h.init]))
  obtain ⟨t,ht,u⟩ := (ev.and self_mem_nhdsWithin).exists
  have e : (Real.exp t:ℂ) • T t x = T t x := congrArg (fun A : ComplexFlow.Evolution X => A t x) he
  have p : 0 < (t:ℝ) := u
  have v : ((Real.exp t:ℂ)-1) • T t x = 0 := by rw [sub_smul,e,one_smul,sub_self]
  have q := sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_right ht)
  exact (Real.one_lt_exp_iff.mpr p).ne' (by exact_mod_cast q)
#print axioms different

include h in
theorem scale_both (t : ℝ≥0) (x : X) :
    (scale T t x - T t x =
      ∫ s in (0:ℝ)..(t:ℝ), scale T (Real.toNNReal (t-s)) (T s.toNNReal x)) ∧
    (scale T t x - T t x =
      ∫ s in (0:ℝ)..(t:ℝ), T (Real.toNNReal (t-s)) (scale T s.toNNReal x)) := by
  have e (s : ℝ) (hs : s ∈ uIcc 0 (t:ℝ)) :
      (Real.toNNReal (t-s) + Real.toNNReal s) = t := by
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [← Real.toNNReal_add (sub_nonneg.mpr hs.2) hs.1, sub_add_cancel,Real.toNNReal_coe]
  have m : (∫ s in (0:ℝ)..(t:ℝ), Real.exp (t-s)) = Real.exp t - 1 := by
    rw [intervalIntegral.integral_comp_sub_left Real.exp,sub_zero,sub_self,integral_exp,Real.exp_zero]
  simp only [scale,ContinuousLinearMap.smul_apply,Complex.coe_smul]
  constructor
  · calc
      _ = ∫ s in (0:ℝ)..(t:ℝ), Real.exp (t-s) • T t x := by
        rw [intervalIntegral.integral_smul_const,m,sub_smul,one_smul]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only
        rw [← h.law,e s hs,Real.coe_toNNReal',max_eq_left (sub_nonneg.mpr ((uIcc_of_le t.coe_nonneg) ▸ hs : s ∈ Icc 0 (t:ℝ)).2)]
  · calc
      _ = ∫ s in (0:ℝ)..(t:ℝ), Real.exp s • T t x := by
        rw [intervalIntegral.integral_smul_const,integral_exp,Real.exp_zero,sub_smul,one_smul]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only
        rw [← Complex.coe_smul (Real.exp (s.toNNReal:ℝ)), map_smul,Complex.coe_smul,← h.law,e s hs,Real.coe_toNNReal',max_eq_left (((uIcc_of_le t.coe_nonneg) ▸ hs : s ∈ Icc 0 (t:ℝ)).1)]
#print axioms scale_both

include h in
theorem reach (bad : ¬ ComplexFlow.TotalFamily (ComplexFlow.orbitsOf T D)) :
    ∃ V, ComplexFlow.IsFlow V ∧ V ≠ T ∧ ∀ t, ∀ d ∈ D, C (V t d) = C (T t d) := by
  unfold ComplexFlow.TotalFamily at bad
  push Not at bad
  obtain ⟨f,hf,x,nx⟩ := bad
  by_cases d0 : ∀ d ∈ D, d = 0
  · refine ⟨scale T,scaled h,different h x (by intro u;rw [u,map_zero] at nx;contradiction),?_⟩
    intro t d hd
    simp [d0 d hd]
  push Not at d0
  obtain ⟨d,hd,nd⟩ := d0
  have a (t) (u) (hu : u ∈ D) : f (T t u) = 0 := hf _ ⟨t,u,hu,rfl⟩
  have b := invisible_perturbation h C D f x d nx nd (fun t => a t d hd) (.inl a)
  exact ⟨_,b.1,b.2.1,b.2.2.1⟩
#print axioms reach

include h in
theorem observe (bad : ¬ ComplexFlow.Observable T C) :
    ∃ V, ComplexFlow.IsFlow V ∧ V ≠ T ∧ ∀ t, ∀ d ∈ D, C (V t d) = C (T t d) := by
  unfold ComplexFlow.Observable at bad
  push Not at bad
  obtain ⟨y,hy,ny⟩ := bad
  by_cases c0 : ∀ x, C x = 0
  · exact ⟨scale T,scaled h,different h y ny,by intros;simp [c0]⟩
  push Not at c0
  obtain ⟨x,hx⟩ := c0
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ (C x) (norm_ne_zero_iff.mpr hx)
  have nonzero : (g.comp C) x ≠ 0 := by
    rw [ContinuousLinearMap.comp_apply,hg]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have b := invisible_perturbation h C D (g.comp C) x y nonzero ny
    (by intro t;simp [hy]) (.inr hy)
  exact ⟨_,b.1,b.2.1,b.2.2.1⟩
#print axioms observe

def iter (T : ComplexFlow.Evolution X) (K : X →L[ℂ] X) (x : X) : ℕ → ℝ≥0 → X
  | 0, t => T t x
  | n+1, t => ∫ s in (0:ℝ)..(t:ℝ), T (Real.toNNReal (t-s)) (K (iter T K x n s.toNNReal))

omit [CompleteSpace X] in
theorem factorial {L : ℝ≥0} {M : ℝ} (pm : 0 ≤ M) (bd : ∀ t ≤ L, ‖T t‖ ≤ M)
    (x : X) (n : ℕ) (t : ℝ≥0) (ht : t ≤ L) :
    ‖iter T K x n t‖ ≤ M*‖x‖*((M*‖K‖*t)^n / n.factorial) := by
  induction n generalizing t with
  | zero =>
    simp only [iter,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    exact ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bd _ ht) (norm_nonneg _))
  | succ n ih =>
    let a := M * (‖K‖*(M*‖x‖*((M*‖K‖)^n / n.factorial)))
    rw [iter]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g:=fun r => a*r^n) t.coe_nonneg
      (Eventually.of_forall fun r hr => ?_)
      ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)).trans ?_
    · have u : r.toNNReal ≤ t := by
        exact_mod_cast (show (↑r.toNNReal:ℝ) ≤ t by rw [Real.coe_toNNReal',max_eq_left hr.1.le];exact hr.2)
      have v : (↑t-r).toNNReal ≤ t := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal',max_eq_left (sub_nonneg.mpr hr.2)]
        linarith [hr.1]
      refine ((T _).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (bd _ (v.trans ht))
        (norm_nonneg _)).trans ?_)
      refine (mul_le_mul_of_nonneg_left ((K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ih r.toNNReal (u.trans ht)) (norm_nonneg _))) pm).trans ?_
      rw [Real.coe_toNNReal',max_eq_left hr.1.le]
      unfold a;rw [mul_pow (M*‖K‖)];exact le_of_eq (by ring)
    · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      unfold a;rw [pow_succ (M*‖K‖*(t:ℝ)),pow_succ (t:ℝ),mul_pow (M*‖K‖)]
      exact le_of_eq (by field_simp)
#print axioms factorial

theorem converges {L : ℝ≥0} {M : ℝ} (pm : 0 ≤ M) (bd : ∀ t ≤ L, ‖T t‖ ≤ M)
    (x : X) (t : ℝ≥0) (ht : t ≤ L) : Summable (fun n => iter T K x n t) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M*‖K‖*t)).mul_left (M*‖x‖))
    (fun n => factorial K pm bd x n t ht)
#print axioms converges

end
end Sampling.Duhamel
