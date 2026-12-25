import Limits
import Mathlib.Tactic.LinearCombination

open Filter Topology Set Metric
open Sampling.Zeros
namespace Sampling.Scales
noncomputable section

def offset (j i : ℕ) := (i-j)+(j-i)

theorem row (S : Finset ℕ) (j : ℕ) (f : ℕ → ℝ) (pos : ∀ n, 0 ≤ f n)
    (sm : Summable f) :
    ∑ i ∈ S, f (offset j i) ≤ 2 * ∑' n, f n := by
  have h (E : Finset ℕ) (inj : Set.InjOn (offset j) (E : Set ℕ)) :
      ∑ i ∈ E, f (offset j i) ≤ ∑' n, f n := by
    rw [← Finset.sum_image inj]
    exact sm.sum_le_tsum _ (fun i _ => pos i)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => j ≤ i),two_mul]
  apply add_le_add
  · apply h
    intro x hx y hy e
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    unfold offset at e
    omega
  · apply h
    intro x hx y hy e
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    unfold offset at e
    omega

def weight (q : ℝ) (n : ℕ) : ℝ := (1+n:ℝ)*q^n

theorem sum_weight {q : ℝ} (hq : 0 < q) (lt : q < 1) : Summable (weight q) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hq])
  unfold weight
  simpa only [add_mul,one_mul,pow_one] using
    (summable_geometric_of_lt_one hq.le lt).add h

theorem tail {q r d : ℝ} (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    {k : ℕ} (sep : r ≤ (q^k)^2 ∨ 1 ≤ r * (q^k)^2) :
    Real.sqrt r * Real.exp (-r*d) ≤ (1+d⁻¹)*q^k := by
  have nn := Real.sqrt_nonneg r
  rcases sep with h|h
  · have le := (Real.sqrt_le_iff.mpr ⟨by positivity,h⟩)
    have e := Real.exp_le_one_iff.mpr (show -r*d ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hd.le)
    calc
      _ ≤ q^k * 1 := mul_le_mul le e (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by rw [mul_one,add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity)
  have one : 1 ≤ Real.sqrt r * q^k := by
    have sq : 1 ≤ (Real.sqrt r * q^k)^2 := by rwa [mul_pow,Real.sq_sqrt hr.le]
    nlinarith [show 0 ≤ Real.sqrt r * q^k from by positivity]
  have ex : r*d*Real.exp (-r*d) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith [Real.add_one_le_exp (r*d)]
  have t : Real.sqrt r * Real.exp (-r*d) * d ≤ q^k := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos hr)
    rw [show Real.sqrt r * (Real.sqrt r * Real.exp (-r*d)*d) =
        r*d*Real.exp (-r*d) by linear_combination Real.exp (-r*d)*d * Real.sq_sqrt hr.le]
    exact ex.trans one
  have y := (le_div_iff₀ hd).mpr t
  rw [div_eq_mul_inv,mul_comm (q^k)] at y
  rw [add_mul,one_mul]
  exact y.trans (le_add_of_nonneg_left (by positivity))


theorem scaled_mass (S : Finset ℕ) (j : ℕ) (r : ℕ → ℝ) (c : ℕ → ℂ)
    {q B d : ℝ} (hq : 0 < q) (lt : q < 1) (hB : 0 ≤ B) (hd : 0 < d)
    (hr : ∀ i ∈ S, 0 < r i)
    (sep : ∀ i ∈ S, r i ≤ (q^(offset j i))^2 ∨ 1 ≤ r i * (q^(offset j i))^2)
    (coeff : ∀ i ∈ S, ‖c i‖ ≤ B*(1+offset j i : ℝ)) :
    (∑ i ∈ S, ‖c i * (Real.sqrt (r i):ℂ)‖ * Real.exp (-r i * d)) ≤
      (B*(1+d⁻¹)) * (2 * ∑' k, weight q k) := by
  have b := row S j (weight q) (fun n => by unfold weight; positivity) (sum_weight hq lt)
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ B*(1+d⁻¹)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  refine (mul_le_mul (coeff i hi) (tail hq (hr i hi) hd (sep i hi)) (by positivity)
    (by positivity)).trans_eq ?_
  unfold weight
  ring

theorem decay_ratio (s : ℕ → ℝ)
    {q : ℝ} (step : ∀ i, s (i+1) ≤ q^2 * s i)
    (i j : ℕ) (h : j ≤ i) : s i ≤ (q^(i-j))^2 * s j := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [Nat.succ_sub h,pow_succ q,mul_pow, mul_comm ((q^(i-j)) ^ 2),mul_assoc]
    exact (step i).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem ratios (s : ℕ → ℝ) (pos : ∀ i, 0 < s i)
    {q : ℝ} (step : ∀ i, s (i+1) ≤ q^2 * s i) (i j : ℕ) :
    s i / s j ≤ (q^offset j i)^2 ∨ 1 ≤ (s i / s j) * (q^offset j i)^2 := by
  unfold offset
  rcases le_total j i with a|a
  · left
    rw [Nat.sub_eq_zero_of_le a,add_zero]
    exact (div_le_iff₀ (pos _)).mpr (decay_ratio s step i j a)
  right
  rw [Nat.sub_eq_zero_of_le a,zero_add, div_mul_eq_mul_div,le_div_iff₀ (pos _),
    one_mul, mul_comm (s i)]
  exact decay_ratio s step j i a


theorem uniform_gap (s : ℕ → ℝ) (pos : ∀ i, 0 < s i)
    {q : ℝ} (hq : 0 < q) (lt : q < 1) (step : ∀ i, s (i+1) ≤ q^2 * s i)
    (i j : ℕ) (ne : i ≠ j) :
    s i / s j ≤ q^2 ∨ (q^2)⁻¹ ≤ s i / s j := by
  have h := pow_le_of_le_one hq.le lt.le (show offset j i ≠ 0 by unfold offset;omega)
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ q^offset j i) h 2
  rcases ratios s pos step i j with e|e
  · exact .inl (e.trans b)
  right
  rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < q^2)]
  exact e.trans (mul_le_mul_of_nonneg_left b (div_pos (pos i) (pos j)).le)

/-- At most M sites per interval of length w after rescaling. -/
def localCount (S : Finset ℂ) (w : ℝ) (M : ℕ) :=
  ∀ t : ℝ, (S.filter fun z => t ≤ z.re ∧ z.re ≤ t+w).card ≤ M

theorem ball_mass (S : Finset ℂ) {w : ℝ} {M : ℕ} (hw : 0 < w)
    (count : localCount S w M) (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    w * ((selected S (ball z δ)).card : ℝ) ≤ M*(2*δ+w) := by
  classical
  let a := z.re - δ
  let E := selected S (ball z δ)
  let bin := fun y : ℂ => ⌊(y.re-a)/w⌋₊
  let N := ⌊(2*δ)/w⌋₊
  have inner (y : ℂ) (hy : y ∈ E) : 0 ≤ y.re-a ∧ y.re-a ≤ 2*δ := by
    have e : y ∈ ball z δ := (Finset.mem_filter.mp hy).2
    rw [mem_ball,dist_eq_norm] at e
    have l := (Complex.abs_re_le_norm (y-z)).trans_lt e
    rw [Complex.sub_re,abs_lt] at l
    unfold a
    constructor <;> linarith
  have bins : E.card ≤ M*(Finset.range (N+1)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := bin)
    · intro y hy
      rw [Finset.mem_range,Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (inner y hy).2 hw.le)
    intro b _
    apply le_trans _ (count (a+b*w))
    apply Finset.card_le_card
    intro y hy
    obtain ⟨m,e⟩ := Finset.mem_filter.mp hy
    have bl : (b:ℝ) ≤ (y.re-a)/w := by rw [← e];exact Nat.floor_le (div_nonneg (inner y m).1 hw.le)
    have bh : (y.re-a)/w < (b:ℝ)+1 := by rw [← e];exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hw] at bl
    rw [div_lt_iff₀ hw] at bh
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,by constructor <;> linarith⟩
  rw [Finset.card_range] at bins
  have e : (E.card:ℝ) ≤ (M:ℝ)*(N+1 : ℝ) := by exact_mod_cast bins
  have hN : (N:ℝ) ≤ (2*δ)/w := Nat.floor_le (by positivity)
  rw [le_div_iff₀ hw] at hN
  calc
    _ ≤ w*(M*(N+1:ℝ)) := mul_le_mul_of_nonneg_left e hw.le
    _ = M*((N:ℝ)*w+w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)


theorem no_concentration {S : ℕ → Finset ℂ} {w : ℕ → ℝ} {M : ℕ}
    (pos : ∀ n, 0 < w n) (small : Tendsto w atTop (𝓝 0))
    (count : ∀ n, localCount (S n) (w n) M) (z : ℂ) (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∀ᶠ n in atTop, mass S w U n < ε := by
  let δ := ε/(4*((M:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨ball z δ,isOpen_ball,mem_ball_self hd,?_⟩
  filter_upwards [small.eventually (gt_mem_nhds hd)] with n hn
  have d : δ * (4*((M:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  apply (ball_mass (S n) (pos n) (count n) z hd).trans_lt
  have e := mul_le_mul_of_nonneg_left (show w n ≤ δ from hn.le) (Nat.cast_nonneg (α:=ℝ) M)
  nlinarith [mul_pos (show 0 < (M : ℝ)+1 by positivity) hd]

def scaled (w : ℝ) (T : Finset ℝ) : Finset ℂ := by
  classical
  exact T.image (fun t => (↑(w*t):ℂ))

theorem scaled_data {T : Finset ℝ} {w : ℝ} {M : ℕ} (hw : 0 < w)
    (loc : ∀ t : ℝ, (T.filter fun y => t ≤ y ∧ y ≤ t+1).card ≤ M) :
    (scaled w T).card = T.card ∧ localCount (scaled w T) w M := by
  classical
  constructor
  · apply Finset.card_image_of_injective
    intro x y e
    exact mul_left_cancel₀ hw.ne' (Complex.ofReal_injective e)
  intro t
  apply le_trans _ (loc (t/w))
  let R := T.filter fun y => t/w ≤ y ∧ y ≤ t/w+1
  apply le_trans _ (Finset.card_image_le (s := R) (f := fun x => (↑(w*x):ℂ)))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨m,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
  simp only [Complex.ofReal_re] at he
  refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_,?_⟩,rfl⟩
  · rw [div_le_iff₀ hw,mul_comm];exact he.1
  · rw [← sub_le_iff_le_add,le_div_iff₀ hw]; nlinarith [he.2]

theorem scaled_sum (T : Finset ℝ) {w : ℝ} (hw : 0 < w) (f : ℂ → ℝ) :
    ∑ z ∈ scaled w T, f z = ∑ t ∈ T, f ↑(w*t) := by
  classical
  exact Finset.sum_image (fun x _ y _ e => mul_left_cancel₀ hw.ne' (Complex.ofReal_injective e))


open Sampling.Limits

/-- Finite normalized rows, before passing to any limit. -/
structure Rows where
  s : ℕ → ℝ
  q : ℝ
  B : ℝ
  pos : ∀ i, 0 < s i
  hq : 0 < q
  lt : q < 1
  hB : 0 ≤ B
  step : ∀ i, s (i+1) ≤ q^2 * s i
  S : ℕ → Finset ℕ
  j : ℕ → ℕ
  c : ℕ → ℕ → ℂ
  mem : ∀ n, j n ∈ S n
  one : ∀ n, c n (j n) = 1
  size : ∀ n i, i ∈ S n → ‖c n i‖ ≤ B * (1 + offset (j n) i : ℝ)

def array (R : Rows) : ArrayData ℕ where
  s := R.S
  j := R.j
  a := fun n i => R.c n i * (Real.sqrt (R.s i / R.s (R.j n)) : ℂ)
  r := fun n i => R.s i / R.s (R.j n)
  pos := fun _ _ _ => (div_pos (R.pos _) (R.pos _)).le
  centre := fun n => by simp [R.mem,R.one,div_self (R.pos _).ne']
  separated := by
    have lt : R.q^2 < 1 := pow_lt_one₀ R.hq.le R.lt (by decide)
    exact ⟨R.q^2,(R.q^2)⁻¹,lt,one_lt_inv₀ (pow_pos R.hq 2) |>.mpr lt,
      fun n i _ ne => uniform_gap _ R.pos R.hq R.lt R.step i _ ne⟩
  weighted := by
    intro d hd
    refine ⟨_,fun n => scaled_mass (R.S n) (R.j n) _ (R.c n) R.hq R.lt R.hB hd
      (fun i _ => div_pos (R.pos i) (R.pos _)) (fun i _ => ratios _ R.pos R.step i _) (R.size n)⟩

theorem escaping_rows (R : Rows) (T : ℕ → Finset ℝ) {a b η : ℝ} {M : ℕ}
    (ha : 0 < a) (he : 0 < η)
    (small : Tendsto (fun n => R.s (R.j n)) atTop (𝓝 0))
    (sites : ∀ n, ∀ t ∈ T n, R.s (R.j n)*t ∈ Icc a b)
    (count : ∀ n, η ≤ R.s (R.j n) * (T n).card)
    (loc : ∀ n, ∀ t : ℝ, ((T n).filter fun y => t ≤ y ∧ y ≤ t+1).card ≤ M) :
    ¬ Tendsto (fun n => ∑ t ∈ T n, R.s (R.j n) *
      ‖signal (array R) n ↑(R.s (R.j n)*t)‖ ^ 2) atTop (𝓝 0) := by
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have kp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have inside : K ⊆ half := by
    rintro _ ⟨x,hx,rfl⟩
    exact ha.trans_le hx.1
  let w (n : ℕ) := R.s (R.j n)
  let S (n : ℕ) := scaled (w n) (T n)
  have p (n : ℕ) : 0 < w n := R.pos _
  intro en
  refine escaping (array R) (S := S) (w := w) kp inside p ?sites he ?count ?localMass ?energy
  case energy =>
    exact en.congr' (Eventually.of_forall fun n => (scaled_sum _ (p n)
      (fun z => w n * ‖signal (array R) n z‖^2)).symm)
  case count =>
    intro n
    unfold S
    rw [(scaled_data (p n) (loc n)).1]
    exact count n
  case localMass =>
    intro z _
    exact no_concentration p small (fun n => (scaled_data (p n) (loc n)).2) z
  case sites =>
    intro n z hz
    classical
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨_,sites n t ht,rfl⟩


theorem fixed_rows (R : Rows) {a b η u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < η) (hu : 0 < u)
    (same : ∀ n, R.s (R.j n) = u) (Λ : Set ℝ)
    (count : ∀ T : ℝ, ∃ (L : ℝ) (S : Finset ℝ), T < L ∧ η*L ≤ (S.card:ℝ) ∧
       ∀ t ∈ S, t ∈ Λ ∧ a*L ≤ t ∧ t ≤ b*L) :
    ¬ ∀ t ∈ Λ, 1 < t → Tendsto (fun n => signal (array R) n ↑(u*t)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (array R).weighted 1 one_pos
  apply stationary (array R) ha hb he hu Λ count (C := C * Real.exp (R.s 0 / u))
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_right (hC n) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  clear hi
  rw [mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right (norm_nonneg _)
  rw [Real.one_le_exp_iff,mul_one]
  have h : R.s i ≤ R.s 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      apply (R.step i).trans
      apply le_trans _ ih
      exact mul_le_of_le_one_left (R.pos _).le (pow_le_one₀ R.hq.le R.lt.le)
  change 0 ≤ -(R.s i/R.s (R.j n)) + R.s 0 / u
  rw [same]
  linarith [div_le_div_of_nonneg_right h hu.le]

/-- Exact cancellation of the rescaling in a single sample. -/
theorem unscale (R : Rows) (n : ℕ) (t : ℝ) :
    (Real.sqrt (R.s (R.j n)) : ℂ) * signal (array R) n ↑(R.s (R.j n)*t) =
      wave (R.S n) (fun i => R.c n i * (Real.sqrt (R.s i):ℂ)) R.s t := by
  simp only [signal,array,wave,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have sr : Real.sqrt (R.s (R.j n)) * Real.sqrt (R.s i / R.s (R.j n)) =
      Real.sqrt (R.s i) := by
    rw [← Real.sqrt_mul (R.pos _).le, mul_div_cancel₀ _ (R.pos _).ne']
  have e : -↑(R.s i / R.s (R.j n)) * (↑(R.s (R.j n)*t):ℂ) = -(R.s i:ℂ)*t := by
    rw [neg_mul,← Complex.ofReal_mul,← mul_assoc,div_mul_cancel₀ _ (R.pos _).ne',
      Complex.ofReal_mul,neg_mul]
  rw [e,← sr,Complex.ofReal_mul]
  ring

#print axioms row
#print axioms sum_weight
#print axioms tail
#print axioms scaled_mass
#print axioms decay_ratio
#print axioms ratios
#print axioms uniform_gap
#print axioms ball_mass
#print axioms no_concentration
#print axioms scaled_data
#print axioms scaled_sum
#print axioms escaping_rows
#print axioms fixed_rows
#print axioms unscale
end
end Sampling.Scales

