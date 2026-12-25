import Counting

open Filter Topology Set
open Sampling.Zeros Sampling.Scales Sampling.Limits
open scoped InnerProductSpace
namespace Sampling.Annuli
noncomputable section

structure Data where
  s : ℕ → ℝ
  q : ℝ
  pos : ∀ i, 0 < s i
  hq : 0 < q
  lt : q < 1
  step : ∀ i, s (i+1) ≤ q^2 * s i
  times : Set ℝ
  nonneg : ∀ t ∈ times, 0 ≤ t
  M : ℕ
  localBound : ∀ T : Finset ℝ, (T : Set ℝ) ⊆ times →
    ∀ t : ℝ, (T.filter fun x => t ≤ x ∧ x ≤ t+1).card ≤ M

variable (D : Data)
theorem maximal (i : ℕ) : D.s i ≤ D.s 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (D.step i).trans ((mul_le_of_le_one_left (D.pos _).le
      (pow_le_one₀ D.hq.le D.lt.le)).trans ih)

theorem laplace {u : ℝ} (hu : 0 < u) (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ D.times) :
    u * (∑ t ∈ T, Real.exp (-u*t)) ≤ D.M * (1+u) := by
  classical
  let b (t : ℝ) := ⌊t⌋₊
  let E := T.image b
  let r := Real.exp (-u)
  have hp : 0 < r := Real.exp_pos _
  have hl : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have row (m : ℕ) :
      ∑ t ∈ T.filter (fun t => b t = m), Real.exp (-u*t) ≤ (D.M:ℝ)*r^m := by
    let A := T.filter (fun t => b t = m)
    have card : A.card ≤ D.M := by
      apply le_trans _ (D.localBound T ht m)
      apply Finset.card_le_card
      intro t hm
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hm
      rw [← eq]
      exact Finset.mem_filter.mpr ⟨mem,Nat.floor_le (D.nonneg _ (ht mem)), (Nat.lt_floor_add_one _).le⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
      (pow_pos hp m).le)
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro t hm
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hm
    rw [← e]
    unfold r
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (b t : ℝ) (-u)]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (D.nonneg _ (ht mem))) (neg_nonpos.mpr hu.le)
  have init : ∑ t ∈ T, Real.exp (-u*t) ≤ D.M * (1-r)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := E) (g := b)
      (fun t h => Finset.mem_image_of_mem b h)]
    apply (Finset.sum_le_sum (fun m _ => row m)).trans
    rw [← Finset.mul_sum,← tsum_geometric_of_lt_one hp.le hl]
    exact mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hp.le hl).sum_le_tsum _ (fun i _ => (pow_pos hp i).le))
      (by positivity)
  have le : u * (1-r)⁻¹ ≤ 1+u := by
    rw [← div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hl)]
    have h : (1+u)*r ≤ 1 := by
      unfold r
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
      linarith [Real.add_one_le_exp u]
    linarith
  apply (mul_le_mul_of_nonneg_left init hu.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left le (by positivity)


def C := (D.M:ℝ)*(1+2*D.s 0)
def mode (i : ℕ) (t : ℝ) : ℝ := Real.sqrt (D.s i) * Real.exp (-(D.s i)*t)

theorem Cnn : 0 ≤ C D := by unfold C;have := D.pos 0; positivity

theorem pair (i j : ℕ) (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ D.times) :
    (∑ t ∈ T, mode D i t * mode D j t) ≤ D.q^(offset j i)*C D := by
  have pi := D.pos i
  have pj := D.pos j
  have m := D.hq
  let u := D.s i+D.s j
  have hu : 0 < u := add_pos pi pj
  have e : Real.sqrt (D.s i)* Real.sqrt (D.s j) ≤ D.q^(offset j i)*u := by
    rw [← Real.sqrt_mul pi.le,Real.sqrt_le_left (by positivity),mul_pow]
    rcases ratios _ D.pos D.step i j with h | h
    · have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ pj).mp h) pj.le
      rw [mul_assoc,← pow_two] at b
      exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pj.le (by unfold u;linarith) 2)
        (sq_nonneg _))
    · rw [div_mul_eq_mul_div,le_div_iff₀ pj,one_mul] at h
      have b := mul_le_mul_of_nonneg_left h pi.le
      rw [← mul_assoc,← pow_two,mul_comm ((D.s i)^2)] at b
      exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi.le (by unfold u;linarith) 2)
        (sq_nonneg _))
  have eq (t : ℝ) : mode D i t * mode D j t =
      Real.sqrt (D.s i) * Real.sqrt (D.s j) * Real.exp (-u*t) := by
    unfold mode u
    rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,← neg_add]
  simp_rw [eq]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right e (Finset.sum_nonneg (fun t _ => (Real.exp_pos _).le))).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos m _).le
  apply (laplace D hu T ht).trans
  exact mul_le_mul_of_nonneg_left (by unfold u; linarith [maximal D i,maximal D j]) (by positivity)

def value (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  wave S (fun i => c i * (Real.sqrt (D.s i):ℂ)) D.s t

theorem each (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ‖value D S c t‖^2 ≤
    ∑ i ∈ S, ∑ j ∈ S, (‖c i‖*‖c j‖) * (mode D i t * mode D j t) := by
  unfold value wave
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans_eq
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,mode]
  ring


def Abundant : Prop :=
  ∃ a b η : ℝ, 0 < a ∧ a < b ∧ 0 < η ∧
    ∀ᶠ j in atTop, ∃ T : Finset ℝ, (T : Set ℝ) ⊆ D.times ∧
      (∀ t ∈ T, D.s j * t ∈ Icc a b) ∧ η ≤ D.s j * T.card

def Diagonal : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ T : Finset ℝ, (T : Set ℝ) ⊆ D.times ∧
    δ ≤ ∑ t ∈ T, (mode D i t)^2

theorem initial {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (T : Finset ℝ)
    (ht : (T : Set ℝ) ⊆ D.times) :
    u * ((T.filter fun t => u*t < a).card : ℝ) ≤ D.M * (a+u) := by
  let F := T.filter fun t => u*t < a
  let N := ⌊a/u⌋₊
  have h : F.card ≤ D.M * (Finset.range (N+1)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun t => ⌊t⌋₊)
    · intro t he
      rw [Finset.mem_range,Nat.lt_succ_iff]
      exact Nat.floor_mono ((lt_div_iff₀' hu).mpr (Finset.mem_filter.mp he).2).le
    intro m _
    apply le_trans _ (D.localBound T ht m)
    apply Finset.card_le_card
    intro t he
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
    have ht' := (Finset.mem_filter.mp mem).1
    rw [← eq]
    exact Finset.mem_filter.mpr ⟨ht',Nat.floor_le (D.nonneg t (ht ht')),(Nat.lt_floor_add_one _).le⟩
  rw [Finset.card_range] at h
  have e : (F.card:ℝ) ≤ (D.M:ℝ)*(N+1 : ℝ) := by exact_mod_cast h
  have hn : (N:ℝ) ≤ a/u := Nat.floor_le (by positivity)
  rw [le_div_iff₀ hu] at hn
  apply (mul_le_mul_of_nonneg_left e hu.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem diagonal_bound (i : ℕ) (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ D.times)
    {a b : ℝ} (ha : 0 < a) :
    (∑ t ∈ T, mode D i t ^ 2) ≤
      D.M * (a+D.s i) + D.s i * ((T.filter fun t => D.s i*t ∈ Icc a b).card : ℝ) +
      Real.exp (-b) * (D.M*(1+D.s 0)) := by
  classical
  let s := D.s i
  have hs : 0 < s := D.pos i
  let g (t : ℝ) := Real.exp (-s*t)
  have e (t : ℝ) (mem : t ∈ T) :
      mode D i t ^ 2 ≤ ((if s*t < a then s else 0) +
        (if s*t ∈ Icc a b then s else 0)) + Real.exp (-b)*(s*g t) := by
    change (Real.sqrt s * g t)^2 ≤ _
    rw [mul_pow,Real.sq_sqrt hs.le]
    have hn : 0 < g t := Real.exp_pos _
    have h1 : g t ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
        (D.nonneg t (ht mem)))
    have sq : s*g t^2 ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ hn.le h1)
    by_cases x : s*t < a
    · rw [if_pos x]
      exact sq.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (ite_nonneg hs.le le_rfl))
        (by positivity))
    rw [if_neg x,zero_add]
    by_cases y : s*t ≤ b
    · rw [if_pos (show s*t ∈ Icc a b from ⟨le_of_not_gt x,y⟩)]
      exact sq.trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg (show s*t ∉ Icc a b from fun h => y h.2),zero_add]
    have l : g t ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by rw [neg_mul]; linarith)
    exact le_trans (le_of_eq (show s*g t^2 = g t * (s*g t) by ring))
      (mul_le_mul_of_nonneg_right l (by positivity))
  apply (Finset.sum_le_sum e).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
  apply add_le_add
  · rw [mul_comm _ s, mul_comm _ s]
    exact add_le_add_left (initial D ha hs T ht) _
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (laplace D hs T ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (maximal D i) 1) (by positivity))



theorem shrinking : Tendsto D.s atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one D.hq.le D.lt).pow 2).mul_const (D.s 0)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (D.pos n).le)
    (fun n => by simpa only [Nat.sub_zero] using decay_ratio _ D.step n 0 (Nat.zero_le n))

theorem necessary (h : Diagonal D) : Abundant D := by
  classical
  obtain ⟨δ,hδ,test⟩ := h
  have ha := ((shrinking D).const_mul (D.M:ℝ))
  rw [mul_zero] at ha
  have small := ha.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))
  obtain ⟨i,hi⟩ := small.exists
  let a := D.s i
  have hp := D.pos i
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (D.M*(1+D.s 0):ℝ)
  rw [zero_mul] at hz
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and
    (hz.eventually (gt_mem_nhds (show 0 < δ/4 by positivity)))).exists
  refine ⟨a,b,δ/4,hp,hb,by positivity,?_⟩
  filter_upwards [small] with j hj
  obtain ⟨T,ht,hs⟩ := test j
  refine ⟨T.filter (fun t => D.s j * t ∈ Icc a b),
    fun t h => ht (Finset.mem_filter.mp h).1,fun t h => (Finset.mem_filter.mp h).2,?_⟩
  have H := diagonal_bound D j T ht (b:=b) hp
  change (D.M:ℝ)*a < δ/4 at hi
  change (D.M:ℝ)*D.s j < δ/4 at hj
  change Real.exp (-b) * (D.M*(1+D.s 0)) < δ/4 at hb'
  dsimp only [a] at *
  linarith

theorem sufficient (h : Abundant D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (S : Finset ℕ) (c : ℕ → ℂ),
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ D.times ∧
      (∑ i ∈ S, ‖c i‖^2) ≤ L * ∑ t ∈ T, ‖value D S c t‖^2 := by
  classical
  obtain ⟨a,b,η,ha,hb,he,hw⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  have all (i : ℕ) : ∃ T : Finset ℝ, (T : Set ℝ) ⊆ D.times ∧
      (∀ t ∈ T, D.s i * t ∈ Icc a b) ∧ (N ≤ i → η ≤ D.s i * T.card) := by
    by_cases hi : N ≤ i
    · obtain ⟨T,ht,x,y⟩ := hN i hi
      exact ⟨T,ht,x,fun _ => y⟩
    exact ⟨∅,by simp,by simp,fun h => (hi h).elim⟩
  choose W sub site mass using all
  exact Counting.lower ⟨D.s,D.q,D.pos,D.hq,D.lt,D.step,D.times,D.M,D.localBound,
    a,b,η,ha,ha.trans hb,he,W,sub,site,eventually_atTop.2 ⟨N,mass⟩⟩



def R := 2 * (1 - D.q)⁻¹

theorem row_bound (S : Finset ℕ) (i : ℕ) :
    (∑ j ∈ S, D.q ^ (offset i j)) ≤ R D := by
  unfold R
  rw [← tsum_geometric_of_lt_one D.hq.le D.lt]
  exact row S i (fun n => D.q^n) (fun n => (pow_pos D.hq n).le)
    (summable_geometric_of_lt_one D.hq.le D.lt)

theorem schur (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, f i*f j*D.q^(offset j i)) ≤ R D * ∑ i ∈ S, f i ^ 2 := by
  let g (i j : ℕ) := f i ^ 2 * D.q ^ offset i j
  have u : ∑ i ∈ S, ∑ j ∈ S, g i j ≤ R D * ∑ i ∈ S, f i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold g
    rw [← Finset.mul_sum,mul_comm (R D)]
    exact mul_le_mul_of_nonneg_left (row_bound D S i) (sq_nonneg _)
  have t (i j : ℕ) : f i*f j*D.q^(offset j i) ≤ (g i j + g j i)/2 := by
    unfold g
    rw [show offset i j = offset j i from Nat.add_comm _ _, ← add_mul]
    have h : f i*f j ≤ (f i^2 + f j^2)/2 := by nlinarith [sq_nonneg (f i - f j)]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h (pow_pos D.hq _).le
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t i j).trans
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => g j i)]
  linarith

def upperConstant := C D * R D + 1
theorem upper_pos : 0 < upperConstant D := by
  have hr : 0 < R D := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr D.lt))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (Cnn D) hr.le) one_pos

theorem upper (S : Finset ℕ) (c : ℕ → ℂ) (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ D.times) :
    (∑ t ∈ T, ‖value D S c t‖^2) ≤ upperConstant D * ∑ i ∈ S, ‖c i‖^2 := by
  apply (Finset.sum_le_sum (fun t _ => each D S c t)).trans
  rw [Finset.sum_comm]
  apply le_trans (b := C D * (∑ i ∈ S, ∑ j ∈ S, ‖c i‖ * ‖c j‖ * D.q ^ offset j i))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum, mul_comm (C D),mul_assoc (‖c i‖ * ‖c j‖)]
    exact mul_le_mul_of_nonneg_left (pair D i j T ht) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left (schur D S (fun i => ‖c i‖)) (Cnn D)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold upperConstant; linarith)
    (Finset.sum_nonneg (fun i _ => sq_nonneg _))



def sites : D.times ↪ ℝ := ⟨Subtype.val, Subtype.val_injective⟩

theorem restrict_set (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ D.times) :
    ∃ F : Finset D.times, F.map (sites D) = T := by
  let u : T ↪ D.times := ⟨fun t => ⟨t.val,ht t.property⟩,
    fun x y h => Subtype.ext (congrArg (fun z : D.times => z.val) h)⟩
  refine ⟨T.attach.map u,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,hm,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hm
    exact v.property
  intro hx
  exact Finset.mem_map.mpr ⟨u ⟨x,hx⟩,Finset.mem_map.mpr
    ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

theorem project_set (F : Finset D.times) : (F.map (sites D) : Set ℝ) ⊆ D.times := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp ht
  exact z.property

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

def coordinate (g : ℕ → ℂ) (i : ℕ) (t : ℝ) :=
  (g i * (Real.sqrt (D.s i):ℂ)) * Complex.exp (-(D.s i:ℂ) * t)

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem test_energy (e : ℕ → H) (v : D.times → H) (g : ℕ → ℂ)
    (hv : ∀ t i, ⟪v t,e i⟫_ℂ = coordinate D g i t.val)
    (S : Finset ℕ) (c : ℕ → ℂ) (F : Finset D.times) :
    ∑ t ∈ F, ‖⟪v t,∑ i ∈ S, c i • e i⟫_ℂ‖^2 =
      ∑ t ∈ F.map (sites D), ‖value D S (fun i => c i * g i) t‖^2 := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  simp only [inner_sum,inner_smul_right,hv,coordinate,value,wave,sites,
    Function.Embedding.coeFn_mk,mul_assoc]

theorem frame_iff (e : ℕ → H) (orth : Orthonormal ℂ e)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (v : D.times → H)
    (g : ℕ → ℂ) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (weights : ∀ i, l ≤ ‖g i‖^2 ∧ ‖g i‖^2 ≤ u)
    (hv : ∀ t i, ⟪v t,e i⟫_ℂ = coordinate D g i t.val) :
    SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) ↔ Abundant D := by
  classical
  let A := fun t => (innerSL ℂ (v t)).restrictScalars ℝ
  rw [show (fun t x => ‖⟪v t,x⟫_ℂ‖^2) = (fun t x => ‖A t x‖^2) from rfl,
    dense_cut_iff A _ hd]
  constructor
  · rintro ⟨a,B,ha,_,_,lo⟩
    apply necessary D
    refine ⟨a/u,by positivity,fun i => ?_⟩
    obtain ⟨F,hF⟩ := lo (e i) (Submodule.subset_span (Set.mem_range_self i))
    refine ⟨F.map (sites D),project_set D F,?_⟩
    change a*‖e i‖^2 ≤ ∑ t ∈ F, ‖⟪v t,e i⟫_ℂ‖^2 at hF
    rw [orth.1 i,one_pow,mul_one] at hF
    have eq (t : D.times) : ‖⟪v t,e i⟫_ℂ‖^2 = ‖g i‖^2 * (mode D i (t:ℝ))^2 := by
      simp only [hv,coordinate,mode,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp,Complex.mul_re,Complex.neg_re,
        Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,mul_pow]
      ring
    simp_rw [eq,← Finset.mul_sum] at hF
    rw [div_le_iff₀' hu,Finset.sum_map]
    exact hF.trans (mul_le_mul_of_nonneg_right (weights i).2
      (Finset.sum_nonneg (fun t _ => sq_nonneg _)))
  intro h
  obtain ⟨L,hL,lo⟩ := sufficient D h
  refine ⟨l/L,upperConstant D * u,by positivity,mul_pos (upper_pos D) hu,?_,?_⟩
  · intro F x hx
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    change ∑ t ∈ F, ‖⟪v t,∑ j ∈ c.support, c j • e j⟫_ℂ‖^2 ≤
      _ * ‖∑ j ∈ c.support, c j • e j‖^2
    rw [test_energy D e v g hv,coefficient_norm e orth,mul_assoc]
    apply (upper D _ _ _ (project_set D F)).trans
    apply mul_le_mul_of_nonneg_left _ (upper_pos D).le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,mul_pow,mul_comm u]
    exact mul_le_mul_of_nonneg_left (weights i).2 (sq_nonneg _)
  intro x hx
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨T,ht,hT⟩ := lo c.support (fun i => c i * g i)
  obtain ⟨F,rfl⟩ := restrict_set D T ht
  refine ⟨F,?_⟩
  change _ * ‖∑ j ∈ c.support, c j • e j‖^2 ≤
    ∑ t ∈ F, ‖⟪v t,∑ j ∈ c.support, c j • e j⟫_ℂ‖^2
  rw [test_energy D e v g hv,coefficient_norm e orth,div_mul_eq_mul_div,div_le_iff₀' hL]
  apply le_trans _ hT
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,mul_pow,mul_comm l]
  exact mul_le_mul_of_nonneg_left (weights i).1 (sq_nonneg _)



/-- Use tangent lines to control the logarithms globally. -/
theorem log_step {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < δ) (lt : δ < 1) (gap : δ*(1-x*y) ≤ y-x) (hy1 : y < 1) :
    -Real.log y ≤ (1-δ)*(-Real.log x) := by
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne',div_sub_one hy.ne',le_div_iff₀ hy] at a
  have b := Real.log_le_sub_one_of_pos (one_div_pos.mpr hy)
  rw [Real.log_div one_ne_zero hy.ne',Real.log_one,zero_sub,
    div_sub_one hy.ne',le_div_iff₀ hy] at b
  have g : δ*(1-x) ≤ y-x := by
    linarith [mul_nonneg hd.le (mul_nonneg hx.le (sub_nonneg.mpr hy1.le))]
  apply le_of_mul_le_mul_right _ hy
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left b hd.le]

theorem log_weight {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hx1 : x < 1) :
    m * (-Real.log x) ≤ 1-x^2 ∧ 1-x^2 ≤ 2 * (-Real.log x) := by
  have xp := hm.trans_le hx
  have b := Real.log_le_sub_one_of_pos (one_div_pos.mpr xp)
  rw [Real.log_div one_ne_zero xp.ne',Real.log_one,zero_sub,
    div_sub_one xp.ne',le_div_iff₀ xp] at b
  have r := Real.log_neg xp hx1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hx (neg_nonneg.mpr r.le)]
  nlinarith [Real.log_le_sub_one_of_pos xp, sq_nonneg (1-x)]

theorem normalize {x m l u : ℝ} {z : ℂ}
    (hm : 0 < m) (hx : m ≤ x) (hx1 : x < 1)
    (hl : 0 < l) (hu : 0 < u) (hz : l*(1-x^2) ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ u*(1-x^2)) :
    l*m ≤ ‖z / (Real.sqrt (-Real.log x):ℂ)‖^2 ∧
     ‖z / (Real.sqrt (-Real.log x):ℂ)‖^2 ≤ u*2 := by
  have hp := neg_pos.mpr (Real.log_neg (hm.trans_le hx) hx1)
  have g := log_weight hm hx hx1
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le,le_div_iff₀ hp,div_le_iff₀ hp,
    mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left g.1 hl.le).trans hz.1,
    hz.2.trans (mul_le_mul_of_nonneg_left g.2 hu.le)⟩

/-- Counting criterion for a positive diagonal orbit, with the given locally
bounded set of observation times. The separation hypothesis follows by
taking a single factor in each Carleson product. -/
theorem counting_iff (Λ : Set ℝ) (nonneg : ∀ t ∈ Λ, 0 ≤ t)
    (M : ℕ) (localBound : ∀ T : Finset ℝ, (T : Set ℝ) ⊆ Λ →
      ∀ t : ℝ, (T.filter fun x => t ≤ x ∧ x ≤ t+1).card ≤ M)
    (x : ℕ → ℝ) (xp : ∀ i, 0 < x i) (xl : ∀ i, x i < 1) (inc : StrictMono x)
    {δ : ℝ} (hd : 0 < δ) (lt : δ < 1)
    (sep : ∀ i, δ*(1-x i*x (i+1)) ≤ x (i+1)-x i)
    (e : ℕ → H) (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (g : H) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (weights : ∀ i, l*(1-(x i)^2) ≤ ‖⟪g,e i⟫_ℂ‖^2 ∧ ‖⟪g,e i⟫_ℂ‖^2 ≤ u*(1-(x i)^2))
    (v : Λ → H) (hv : ∀ t i, ⟪v t,e i⟫_ℂ = ⟪g,e i⟫_ℂ * ((x i ^ t.val : ℝ) : ℂ)) :
    SumFrame (fun t y => ‖⟪v t,y⟫_ℂ‖^2) ↔
    ∃ a b η : ℝ, 0 < a ∧ a < b ∧ 0 < η ∧
      ∀ᶠ j in atTop, ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Λ ∧
        (∀ t ∈ T, (-Real.log (x j)) * t ∈ Icc a b) ∧ η ≤ (-Real.log (x j)) * T.card := by
  let q := Real.sqrt (1-δ)
  have pq : 0 < q := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  have q2 : q^2 = 1-δ := Real.sq_sqrt (sub_nonneg.mpr lt.le)
  have q1 : q < 1 := by nlinarith
  let s := fun j => -Real.log (x j)
  have ps : ∀ j, 0 < s j := fun j => neg_pos.mpr (Real.log_neg (xp j) (xl j))
  have dec : ∀ i, s (i+1) ≤ q^2 * s i := by
    intro i
    rw [q2]
    exact log_step (xp i) (xp _) hd lt (sep i) (xl _)
  let P : Data := ⟨s,q,ps,pq,q1,dec,Λ,nonneg,M,localBound⟩
  let r := fun i => ⟪g,e i⟫_ℂ / (Real.sqrt (s i) : ℂ)
  apply frame_iff P e orth dense v r (mul_pos hl (xp 0)) (mul_pos hu (by norm_num : (0:ℝ)<2))
  · intro i
    exact normalize (xp 0) (inc.monotone (Nat.zero_le i)) (xl i) hl hu (weights i)
  intro t i
  have nz : (Real.sqrt (s i):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ps i)).ne'
  change ⟪v t,e i⟫_ℂ = (r i * (Real.sqrt (s i):ℂ)) * Complex.exp (-(s i:ℂ) * t.val)
  unfold r
  rw [hv,div_mul_cancel₀ _ nz,Real.rpow_def_of_pos (xp i),Complex.ofReal_exp,
    Complex.ofReal_mul]
  simp [s]



theorem windows_finite (Λ : Set ℝ) (nonneg : ∀ t ∈ Λ, 0 ≤ t)
    (M : ℕ) (bound : ∀ t : ℝ, 0 ≤ t → ∀ F : Finset ℝ,
      (F : Set ℝ) ⊆ Λ ∩ Icc t (t+1) → F.card ≤ M) (u v : ℝ) :
    (Λ ∩ Icc u v).Finite := by
  classical
  by_contra h
  let I := Finset.range (⌊v⌋₊+1)
  obtain ⟨T,ht,card⟩ := (Set.not_finite.mp h).exists_subset_card_eq (M*I.card+1)
  have le : T.card ≤ M*I.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun t => ⌊t⌋₊)
    · intro t he
      rw [Finset.mem_range,Nat.lt_succ_iff]
      exact Nat.floor_mono (ht he).2.2
    intro m _
    apply bound m (Nat.cast_nonneg _)
    intro t he
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
    rw [← eq]
    exact ⟨(ht mem).1,Nat.floor_le (nonneg _ (ht mem).1),(Nat.lt_floor_add_one _).le⟩
  omega

/-- The finite-subproduct form of Carleson separation and the
actual cardinalities of closed sampling windows. -/
theorem carleson (Λ : Set ℝ) (nonneg : ∀ t ∈ Λ, 0 ≤ t)
    (M : ℕ) (bound : ∀ t : ℝ, 0 ≤ t → ∀ F : Finset ℝ,
      (F : Set ℝ) ⊆ Λ ∩ Icc t (t+1) → F.card ≤ M)
    (x : ℕ → ℝ) (xp : ∀ i, 0 < x i) (xl : ∀ i, x i < 1) (inc : StrictMono x)
    (separation : ∃ d : ℝ, 0 < d ∧ ∀ i (S : Finset ℕ), i ∉ S →
      d ≤ ∏ j ∈ S, |(x j - x i)/(1-x i*x j)|)
    (e : ℕ → H) (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (g : H) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (weights : ∀ i, l*(1-(x i)^2) ≤ ‖⟪g,e i⟫_ℂ‖^2 ∧ ‖⟪g,e i⟫_ℂ‖^2 ≤ u*(1-(x i)^2))
    (v : Λ → H) (hv : ∀ t i, ⟪v t,e i⟫_ℂ = ⟪g,e i⟫_ℂ * ((x i ^ t.val : ℝ) : ℂ)) :
    SumFrame (fun t y => ‖⟪v t,y⟫_ℂ‖^2) ↔
    ∃ a b η : ℝ, 0 < a ∧ a < b ∧ 0 < η ∧
      ∀ᶠ j in atTop, η ≤ (-Real.log (x j)) *
        ((Λ ∩ Icc (a/(-Real.log (x j))) (b/(-Real.log (x j)))).ncard : ℝ) := by
  classical
  obtain ⟨d,hd,h⟩ := separation
  let δ := min d (1/2)
  have pos : 0 < δ := lt_min hd (by norm_num)
  have lt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have sep (i : ℕ) : δ*(1-x i*x (i+1)) ≤ x (i+1)-x i := by
    have k := h i {i+1} (by simp)
    have p : 0 < 1-x i*x (i+1) := sub_pos.mpr
      ((mul_lt_of_lt_one_left (xp (i+1)) (xl i)).trans (xl (i+1)))
    have r := div_pos (sub_pos.mpr (inc (Nat.lt_succ_self i))) p
    rw [Finset.prod_singleton,abs_of_pos r] at k
    exact (le_div_iff₀ p).mp ((min_le_left d _).trans k)
  have loc : ∀ T : Finset ℝ, (T : Set ℝ) ⊆ Λ →
      ∀ t : ℝ, (T.filter fun y => t ≤ y ∧ y ≤ t+1).card ≤ M := by
    intro T ht t
    apply bound (max t 0) (le_max_right _ _)
    intro y hy
    obtain ⟨mem,p,q⟩ := Finset.mem_filter.mp hy
    exact ⟨ht mem,max_le p (nonneg y (ht mem)),q.trans (add_le_add_left (le_max_left _ _) _)⟩
  rw [counting_iff Λ nonneg M loc x xp xl inc pos lt sep e orth dense g hl hu weights v hv]
  have cv (s t a b : ℝ) (hs : 0 < s) : s*t ∈ Icc a b ↔ t ∈ Icc (a/s) (b/s) := by
    simp only [Set.mem_Icc,div_le_iff₀ hs,le_div_iff₀ hs,mul_comm t s]
  constructor
  · rintro ⟨a,b,η,ha,hb,he,H⟩
    refine ⟨a,b,η,ha,hb,he,?_⟩
    filter_upwards [H] with j hj
    obtain ⟨T,sub,site,mass⟩ := hj
    have hs := neg_pos.mpr (Real.log_neg (xp j) (xl j))
    apply mass.trans
    apply mul_le_mul_of_nonneg_left _ hs.le
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun t ht => ⟨sub ht,(cv _ _ a b hs).mp (site t ht)⟩)
      (windows_finite Λ nonneg M bound _ _)
  rintro ⟨a,b,η,ha,hb,he,H⟩
  refine ⟨a,b,η,ha,hb,he,?_⟩
  filter_upwards [H] with j hj
  have hs := neg_pos.mpr (Real.log_neg (xp j) (xl j))
  have fin := windows_finite Λ nonneg M bound (a/(-Real.log (x j))) (b/(-Real.log (x j)))
  rw [Set.ncard_eq_toFinset_card _ fin] at hj
  exact ⟨fin.toFinset,fun t ht => (fin.mem_toFinset.mp ht).1,
    fun t ht => (cv _ _ a b hs).mpr (fin.mem_toFinset.mp ht).2,hj⟩

#print axioms maximal
#print axioms laplace
#print axioms Cnn
#print axioms pair
#print axioms each
#print axioms initial
#print axioms diagonal_bound
#print axioms shrinking
#print axioms necessary
#print axioms sufficient
#print axioms row_bound
#print axioms schur
#print axioms upper_pos
#print axioms upper
#print axioms restrict_set
#print axioms project_set
#print axioms test_energy
#print axioms frame_iff
#print axioms log_step
#print axioms log_weight
#print axioms normalize
#print axioms counting_iff
#print axioms windows_finite
#print axioms carleson
end
end Sampling.Annuli
