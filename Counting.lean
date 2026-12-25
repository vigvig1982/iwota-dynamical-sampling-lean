import Scales
import Mathlib.Analysis.PSeries

open Filter Topology Set
open Sampling.Zeros Sampling.Scales Sampling.Limits
namespace Sampling.Counting
noncomputable section

structure Plan where
  s : ℕ → ℝ
  q : ℝ
  pos : ∀ i, 0 < s i
  hq : 0 < q
  lt : q < 1
  step : ∀ i, s (i+1) ≤ q^2 * s i
  times : Set ℝ
  M : ℕ
  localBound : ∀ T : Finset ℝ, (T : Set ℝ) ⊆ times →
    ∀ t : ℝ, (T.filter fun x => t ≤ x ∧ x ≤ t+1).card ≤ M
  a : ℝ
  b : ℝ
  η : ℝ
  ha : 0 < a
  hb : 0 < b
  he : 0 < η
  W : ℕ → Finset ℝ
  subset : ∀ i, (W i : Set ℝ) ⊆ times
  site : ∀ i, ∀ t ∈ W i, s i*t ∈ Icc a b
  mass : ∀ᶠ i in atTop, η ≤ s i * (W i).card

variable (P : Plan)
theorem shrinking : Tendsto P.s atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one P.hq.le P.lt).pow 2
  have t := h.mul_const (P.s 0)
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun n => (P.pos n).le)
    (fun n => by simpa only [Nat.sub_zero] using decay_ratio _ P.step n 0 (Nat.zero_le n))

theorem overlap : ∃ D : ℕ, ∀ S : Finset ℕ, ∀ t : ℝ,
    (S.filter fun i => t ∈ P.W i).card ≤ D := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.hq.le P.lt).pow 2).mul_const P.b
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  obtain ⟨D,hD⟩ := (h.eventually (gt_mem_nhds P.ha)).exists
  refine ⟨D,fun S t => ?_⟩
  let A := S.filter fun i => t ∈ P.W i
  by_cases ne : A.Nonempty
  · let j := A.min' ne
    have hj := P.site j t (Finset.mem_filter.mp (A.min'_mem ne)).2
    have ht : 0 < t := pos_of_mul_pos_right (P.ha.trans_le hj.1) (P.pos _).le
    refine (Finset.card_le_card_of_injOn (t := Finset.range D) (fun i => i-j) ?_ ?_).trans_eq (Finset.card_range _)
    · intro i hi
      have m : j ≤ i := A.min'_le _ hi
      have hi' := P.site i t (Finset.mem_filter.mp hi).2
      change i-j ∈ Finset.range D
      rw [Finset.mem_range]
      by_contra! hle
      have e := pow_le_pow_of_le_one P.hq.le P.lt.le hle
      have g := mul_le_mul_of_nonneg_right (decay_ratio _ P.step i j m) ht.le
      rw [mul_assoc] at g
      have b := mul_le_mul (pow_le_pow_left₀ (pow_pos P.hq _).le e 2) hj.2
        (P.ha.trans_le hj.1).le (sq_nonneg _)
      exact (not_lt_of_ge (hi'.1.trans (g.trans b))) hD
    · intro x hx y hy e
      have hx' : j ≤ x := A.min'_le _ hx
      have hy' : j ≤ y := A.min'_le _ hy
      dsimp at e
      omega
  · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)).le.trans (Nat.zero_le _)


theorem double_count (S : Finset ℕ) (y : ℝ → ℝ) (hy : ∀ t, 0 ≤ y t)
    {D : ℕ} (cov : ∀ t : ℝ, (S.filter fun i => t ∈ P.W i).card ≤ D) :
    (∑ i ∈ S, ∑ t ∈ P.W i, y t) ≤ (D:ℝ) * (∑ t ∈ S.biUnion P.W, y t) := by
  classical
  let U := S.biUnion P.W
  have id (i : ℕ) (hi : i ∈ S) :
      ∑ t ∈ P.W i, y t = ∑ t ∈ U, if t ∈ P.W i then y t else 0 := by
    rw [← Finset.sum_filter]
    have u : U.filter (fun t => t ∈ P.W i) = P.W i := by
      ext t
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
    rw [u]
  rw [Finset.sum_congr rfl id, Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cov t) (hy _)

theorem large_windows (L : ℝ) :
    ∃ (R : ℝ) (S : Finset ℝ), L < R ∧ P.η * R ≤ (S.card:ℝ) ∧
       ∀ t ∈ S, t ∈ P.times ∧ P.a*R ≤ t ∧ t ≤ P.b*R := by
  have h := (shrinking P).const_mul L
  rw [mul_zero] at h
  obtain ⟨i,hi,hm⟩ := ((h.eventually (gt_mem_nhds one_pos)).and P.mass).exists
  refine ⟨1/P.s i,P.W i,(lt_div_iff₀ (P.pos i)).mpr hi,?_,fun t ht => ⟨P.subset _ ht,?_⟩⟩
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (P.pos i),mul_comm _ (P.s i)]
    exact hm
  · obtain ⟨a,b⟩ := P.site i t ht
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (P.pos i),← mul_div_assoc,mul_one,
      le_div_iff₀ (P.pos i),mul_comm t]
    exact ⟨a,b⟩


def w (n : ℕ) : ℝ := 1/(1+n : ℝ)^2
def K := ∑' n, w n
theorem w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

theorem w_sum : Summable w := by
  have m := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))
  have h := (summable_nat_add_iff 1).mpr m
  unfold w
  simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] using h

theorem Kpos : 0 < K := w_sum.tsum_pos (fun i => (w_pos i).le) 0 (w_pos 0)

def cost (S : Finset ℕ) (b : ℕ → ℝ) (j : ℕ) :=
  w j * (∑ i ∈ S, b i) + ∑ i ∈ S, w (offset j i) * b i

theorem bill (S : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∑ j ∈ S, cost S b j ≤ 3*K * (∑ i ∈ S, b i) := by
  have mass : 0 ≤ ∑ i ∈ S, b i := Finset.sum_nonneg (fun i _ => hb i)
  unfold cost
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_comm]
  have l : ∑ j ∈ S, w j ≤ K := w_sum.sum_le_tsum S (fun i _ => (w_pos i).le)
  have r : (∑ i ∈ S, ∑ j ∈ S, w (offset j i) * b i) ≤ 2*K * (∑ i ∈ S, b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    have h : ∀ j, offset j i = offset i j := fun j => Nat.add_comm _ _
    simp_rw [h]
    exact mul_le_mul_of_nonneg_right (row S i w (fun n => (w_pos n).le) w_sum) (hb i)
  linarith [mul_le_mul_of_nonneg_right l mass]

def B : ℝ := Real.sqrt (3*K+1)
theorem Bpos : 0 < B := Real.sqrt_pos.mpr (by linarith [Kpos])

theorem select_row (S : Finset ℕ) (b v : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hv : ∀ i, 0 ≤ v i)
    (small : ∑ i ∈ S, v i < ∑ i ∈ S, b i) :
    ∃ j ∈ S, 0 < b j ∧ w j * (∑ i ∈ S, b i) ≤ B^2*b j ∧ v j ≤ B^2*b j ∧
      ∀ i ∈ S, b i ≤ (B*(1+offset j i : ℝ))^2 * b j := by
  have whole : ∑ j ∈ S, (cost S b j + v j) < ∑ j ∈ S, B^2 * b j := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,B,Real.sq_sqrt (by linarith [Kpos])]
    linarith [bill S b hb]
  obtain ⟨j,hj,h⟩ := Finset.exists_lt_of_sum_lt whole
  unfold cost at h
  have p := mul_nonneg (w_pos j).le (Finset.sum_nonneg (s := S) (fun i _ => hb i))
  have q (i : ℕ) (_ : i ∈ S) := mul_nonneg (w_pos (offset j i)).le (hb i)
  have z := Finset.sum_nonneg q
  refine ⟨j,hj,pos_of_mul_pos_right (by linarith [hv j] : 0 < B^2*b j)
    (sq_nonneg _),by linarith [hv j],by linarith,fun i hi => ?_⟩
  have a : w (offset j i) * b i ≤ B^2*b j := by
    have e := Finset.single_le_sum q hi
    linarith [hv j]
  rw [w,one_div,inv_mul_le_iff₀ (by positivity)] at a
  exact a.trans_eq (by ring)


def measurement (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  wave S (fun i => c i * (Real.sqrt (P.s i):ℂ)) P.s t

def Lower : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ (S : Finset ℕ) (c : ℕ → ℂ),
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ P.times ∧
      (∑ i ∈ S, ‖c i‖^2) ≤ L * ∑ t ∈ T, ‖measurement P S c t‖^2

theorem rescale (S : Finset ℕ) (c : ℕ → ℂ) (j : ℕ) (hj : c j ≠ 0) (t : ℝ) :
    ‖measurement P S c t‖^2 =
      ‖measurement P S (fun i => c i / c j) t‖^2 * ‖c j‖^2 := by
  have eq : measurement P S c t = measurement P S (fun i => c i / c j) t * c j := by
    unfold measurement wave
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [eq,norm_mul,mul_pow]

theorem pick (fail : ¬ Lower P) {k : ℝ} (hk : 1 ≤ k) :
    ∃ (S : Finset ℕ) (j : ℕ) (c : ℕ → ℂ),
    j ∈ S ∧ c j = 1 ∧ (∀ i ∈ S, ‖c i‖ ≤ B*(1+offset j i : ℝ)) ∧
    k * (∑ t ∈ P.W j, ‖measurement P S c t‖^2) ≤ B^2 ∧
    (∀ t ∈ P.times, w j * (k * ‖measurement P S c t‖^2) ≤ B^2) := by
  classical
  obtain ⟨D,hD⟩ := overlap P
  have hp : 0 < k := one_pos.trans_le hk
  unfold Lower at fail
  push Not at fail
  obtain ⟨S,c,bad⟩ := fail ((D+1:ℝ)*k) (by positivity)
  let b := fun i => ‖c i‖^2
  let y := fun t => ‖measurement P S c t‖^2
  let v := fun i => k * ∑ t ∈ P.W i, y t
  have hy : ∀ t, 0 ≤ y t := fun t => sq_nonneg _
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg hp.le (Finset.sum_nonneg fun t _ => hy t)
  have cmp (T : Finset ℝ) (ht : (T : Set ℝ) ⊆ P.times) :
      (k * (D:ℝ)) * (∑ t ∈ T, y t) < ∑ i ∈ S, b i := by
    have le : k*(D:ℝ) ≤ (D+1:ℝ)*k := by nlinarith
    exact (mul_le_mul_of_nonneg_right le (Finset.sum_nonneg (fun t _ => hy t))).trans_lt (bad T ht)
  have small : ∑ i ∈ S, v i < ∑ i ∈ S, b i := by
    have ht : (↑(S.biUnion P.W) : Set ℝ) ⊆ P.times := by
      intro t h
      obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp h
      exact P.subset _ mem
    unfold v
    rw [← Finset.mul_sum]
    refine lt_of_le_of_lt ?_ (cmp _ ht)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (double_count P S y hy (hD S)) hp.le
  obtain ⟨j,hj,pos,tax,area,controlled⟩ :=
    select_row S b v (fun i => sq_nonneg _) hv small
  have nz : c j ≠ 0 := fun h => by simp [b,h] at pos
  refine ⟨S,j,fun i => c i / c j,hj, div_self nz,?_,?_,?_⟩
  · intro i hi
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr nz)]
    apply (sq_le_sq₀ (norm_nonneg _) (by have := Bpos; positivity)).mp
    rw [mul_pow]
    exact controlled i hi
  · unfold v y at area
    simp_rw [rescale P S c j nz] at area
    rw [← Finset.sum_mul,← mul_assoc] at area
    exact le_of_mul_le_mul_right area pos
  · intro t ht
    have r := bad {t} (by simpa using ht)
    rw [Finset.sum_singleton] at r
    have h : k*‖measurement P S c t‖^2 ≤ ∑ i ∈ S, b i :=
      le_trans (mul_le_mul_of_nonneg_right
        (show k ≤ (D+1:ℝ)*k by nlinarith [(Nat.cast_nonneg (α:=ℝ) D)]) (sq_nonneg _)) r.le
    have e := (mul_le_mul_of_nonneg_left h (w_pos j).le).trans tax
    rw [rescale P S c j nz,← mul_assoc,← mul_assoc] at e
    rw [← mul_assoc]
    exact le_of_mul_le_mul_right e pos


theorem split (j : ℕ → ℕ) :
    Tendsto j atTop atTop ∨ ∃ p : ℕ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ n, j (φ n) = p := by
  by_cases h : ∃ p, ∃ᶠ n in atTop, j n = p
  · obtain ⟨p,fr⟩ := h
    exact .inr ⟨p,frequently_iff_seq_forall.mp fr⟩
  left
  rw [Filter.tendsto_atTop]
  intro p
  have e : ∀ᶠ n in atTop, ∀ i ∈ Finset.range p, j n ≠ i := by
    rw [eventually_all_finset]
    exact fun i _ => not_frequently.mp (fun y => h ⟨i,y⟩)
  filter_upwards [e] with n hn
  exact le_of_not_gt (fun lt => hn _ (Finset.mem_range.mpr lt) rfl)

theorem vanishing {f : ℕ → ℝ} (pos : ∀ n, 0 ≤ f n)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ}
    (bound : ∀ n, (φ n + 1 : ℝ) * f n ≤ C) :
    Tendsto f atTop (𝓝 0) := by
  have k : Tendsto (fun n => (φ n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (φ n : ℝ) ≤ (φ n + 1 : ℝ) by linarith)
      (tendsto_natCast_atTop_atTop.comp hφ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x:=C)).div_atTop k) pos
  intro n
  exact (le_div_iff₀' (by positivity : 0 < (φ n + 1 : ℝ))).mpr (bound n)

theorem energy (R : Rows) (sEq : R.s = P.s) (n : ℕ) (t : ℝ) :
    ‖measurement P (R.S n) (R.c n) t‖^2 = R.s (R.j n) *
      ‖signal (array R) n ↑(R.s (R.j n)*t)‖^2 := by
  unfold measurement
  rw [← sEq,← unscale R n t,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (R.pos _).le]

theorem lower : Lower P := by
  by_contra fail
  have k (n : ℕ) : 1 ≤ (n+1:ℝ) := by simp
  choose S j c mem one size area single using (fun n => pick P fail (k n))
  let R (φ : ℕ → ℕ) : Rows :=
    ⟨P.s,P.q,B,P.pos,P.hq,P.lt,Bpos.le,P.step,S ∘ φ,j ∘ φ,
      c ∘ φ,fun n => mem _,fun n => one _,fun n => size _⟩
  rcases split j with up | ⟨p,φ,hφ,same⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (up.eventually P.mass)
    let φ := fun n : ℕ => n+N
    have hφ : Tendsto φ atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
    let T := fun n => P.W (j (φ n))
    apply escaping_rows (R φ) T P.ha P.he ((shrinking P).comp (up.comp hφ))
      (fun n => P.site _) (fun n => hN _ (Nat.le_add_left N n))
      (fun n => P.localBound (T n) (P.subset _))
    apply vanishing (fun n => Finset.sum_nonneg fun t _ => mul_nonneg ((R φ).pos _).le
      (sq_nonneg _)) hφ (C := B^2)
    intro n
    simp_rw [← energy P (R φ) rfl]
    exact area (φ n)
  · apply fixed_rows (R φ) P.ha P.hb P.he (P.pos p) (fun n => congrArg P.s (same n))
      P.times (large_windows P)
    intro t ht _
    have h : Tendsto (fun n => ‖signal (array (R φ)) n ↑(P.s p*t)‖^2) atTop (𝓝 0) := by
      apply vanishing (fun n => sq_nonneg _) hφ (C := B^2 / (w p * P.s p))
      intro n
      have e := single (φ n) t ht
      change w (j (φ n)) * ((φ n + 1:ℝ) *
        ‖measurement P ((R φ).S n) ((R φ).c n) t‖^2) ≤ B^2 at e
      rw [energy P (R φ) rfl] at e
      have eq : (R φ).s ((R φ).j n) = P.s p := congrArg P.s (same n)
      rw [eq,same] at e
      rw [le_div_iff₀ (mul_pos (w_pos p) (P.pos p))]
      exact (show _ = w p * ((φ n + 1:ℝ) * (P.s p * ‖signal (array (R φ)) n ↑(P.s p*t)‖^2)) by ring).le.trans e
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h)

#print axioms shrinking
#print axioms overlap
#print axioms double_count
#print axioms large_windows
#print axioms w_pos
#print axioms w_sum
#print axioms Kpos
#print axioms bill
#print axioms Bpos
#print axioms select_row
#print axioms rescale
#print axioms pick
#print axioms split
#print axioms vanishing
#print axioms energy
#print axioms lower
end
end Sampling.Counting

