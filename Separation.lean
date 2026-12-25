import Annuli
open Sampling.Scales
open Filter Topology
namespace Sampling.Separated
noncomputable section

def uniform (x : ℕ → ℝ) := ∃ d : ℝ, 0 < d ∧ ∀ i (S : Finset ℕ), i ∉ S →
  d ≤ ∏ j ∈ S, |(x j-x i)/(1-x i*x j)|

def q : ℝ := 4/5

theorem factor {x y u : ℝ} (px : 0 < x) (hx : x < 1) (hy : y < 1)
    (hu : 0 ≤ u) (small : u ≤ q) (gap : 1-y ≤ u*(1-x)) :
    Real.exp (-10*u) ≤ |(y-x)/(1-x*y)| := by
  unfold q at small
  have den : 0 < 1-x*y := by nlinarith
  have sep : x < y := by nlinarith
  have d : 1-x*y ≤ (1+u)*(1-x) := by nlinarith
  have n : (1-u)*(1-x) ≤ y-x := by linarith
  have e : (1+u) ≤ (1+10*u)*(1-u) := by nlinarith
  rw [abs_of_pos (div_pos (by linarith) den),show -10*u = -(10*u) by ring,Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm _ (Real.exp _),← mul_div_assoc,le_div_iff₀ den,one_mul]
  exact d.trans ((mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ 1-x)).trans
    (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (10*u)]) n
        (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le))
#print axioms factor

theorem carleson (x : ℕ → ℝ) (p : ∀ i, 0 < x i) (b : ∀ i, x i < 1)
    (step : ∀ i, 1-x (i+1) ≤ q*(1-x i)) : StrictMono x ∧ uniform x := by
  have hq : 0 < q := by unfold q;norm_num
  have lq : q < 1 := by unfold q;norm_num
  have decay (i k : ℕ) : 1-x (i+k) ≤ q^k*(1-x i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih hq.le)
  have pair (i j : ℕ) (h : i < j) :
      Real.exp (-10*q^(offset i j)) ≤ |(x j-x i)/(1-x i*x j)| := by
    rw [show offset i j = j-i by unfold offset;omega]
    apply factor (p i) (b i) (b j) (pow_nonneg hq.le _)
    · simpa using pow_le_pow_of_le_one hq.le lq.le (show 1 ≤ j-i by omega)
    · simpa [Nat.add_sub_of_le h.le] using decay i (j-i)
  refine ⟨strictMono_nat_of_lt_succ (fun i => by
    have := step i; unfold q at this;linarith [b i]),Real.exp (-100),Real.exp_pos _,?_⟩
  intro i S hi
  have total := row S i (fun n => q^n) (fun n => pow_nonneg hq.le n)
    (summable_geometric_of_lt_one hq.le lq)
  rw [tsum_geometric_of_lt_one hq.le lq] at total
  have bd : -100 ≤ ∑ j ∈ S, -10*q^(offset i j) := by
    rw [← Finset.mul_sum]
    rw [show (1-q)⁻¹ = 5 by unfold q;norm_num] at total
    linarith
  apply (Real.exp_le_exp.mpr bd).trans
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) ?_
  intro j hj
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hi (e.symm ▸ hj)) with h|h
  · exact pair i j h
  · rw [show offset i j = offset j i from Nat.add_comm _ _,abs_div,abs_sub_comm,
      mul_comm (x i),← abs_div]
    exact pair j i h
#print axioms carleson

theorem exponential {s : ℕ → ℝ} (hs : ∀ i, 0<s i) (small : ∀ i, s i ≤ 1/4)
    (gap : ∀ i, 4*s (i+1) ≤ s i) :
    StrictMono (fun i => Real.exp (-s i)) ∧ uniform (fun i => Real.exp (-s i)) := by
  refine carleson _ (fun _ => Real.exp_pos _) (fun i => Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hs i))) ?_
  intro i
  have low := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s i)) (Real.exp_pos (-s i)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at low
  have h : 1-Real.exp (-s (i+1)) ≤ 5/16*(1-Real.exp (-s i)) := by
    have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hs i))
    have hh : s i ≤ 5/4*(1-Real.exp (-s i)) := by nlinarith [small i]
    linarith [Real.add_one_le_exp (-s (i+1)),gap i]
  unfold q
  linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hs i))]
#print axioms exponential

open Set
open scoped InnerProductSpace

/-- The auxiliary integer is √R. Index zero corresponds to R₁. -/
def root : ℕ → ℕ
  | 0 => 2
  | i+1 => root i ^ 2
def R (i : ℕ) := root i ^ 2
def S (i : ℕ) := root i ^ 3
def times : Set ℝ := {t | ∃ j n : ℕ, R j ≤ n ∧ n ≤ 2*R j ∧ t = n}

theorem grows (i : ℕ) : i+2 ≤ root i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [root];nlinarith
#print axioms grows

theorem rates (u : ℕ → ℕ) (b : ∀ i, 4 ≤ u i) (h : ∀ i, u (i+1) = u i ^ 2) :
    StrictMono (fun i => Real.exp (-(u i : ℝ)⁻¹)) ∧
      uniform (fun i => Real.exp (-(u i : ℝ)⁻¹)) := by
  have big (i) : (4:ℝ) ≤ u i := by exact_mod_cast b i
  have pos (i) : (0:ℝ) < u i := by linarith [big i]
  refine exponential (s:=fun i => (u i:ℝ)⁻¹) (fun i => inv_pos.mpr (pos i)) ?_ ?_
  · intro i
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (big i)
  intro i
  dsimp only
  rw [h,Nat.cast_pow]
  have := pos i
  field_simp
  exact big i
#print axioms rates

theorem geometry :
    (R 0 = 4 ∧ ∀ n, R (n+1) = R n ^ 2) ∧
    (∀ i, (S i:ℝ) = R i * Real.sqrt (R i)) ∧
    (StrictMono (fun i => Real.exp (-(R i : ℝ)⁻¹)) ∧ uniform (fun i => Real.exp (-(R i : ℝ)⁻¹))) ∧
    (StrictMono (fun i => Real.exp (-(S i : ℝ)⁻¹)) ∧ uniform (fun i => Real.exp (-(S i : ℝ)⁻¹))) := by
  have big (i) : 4 ≤ R i := by unfold R; nlinarith [grows i]
  refine ⟨⟨rfl,fun _ => rfl⟩,?_,rates R big (fun _ => rfl),rates S ?_ ?_⟩
  · intro i
    simp [R,S,Real.sqrt_sq]
    ring
  · intro i
    have m := big i
    unfold R at m
    unfold S
    nlinarith [grows i,mul_le_mul_of_nonneg_right m (Nat.zero_le (root i))]
  · intro i
    simp only [S,root];ring
#print axioms geometry

theorem local_count (t : ℝ) (ht : 0 ≤ t) (F : Finset ℝ)
    (h : (F : Set ℝ) ⊆ times ∩ Icc t (t+1)) : F.card ≤ 2 := by
  classical
  let k := ⌊t⌋₊
  have sub : F ⊆ {(k:ℝ),((k+1:ℕ):ℝ)} := by
    intro x hx
    obtain ⟨⟨j,n,_,_,rfl⟩,l,u⟩ := h hx
    have a : k ≤ n := by exact_mod_cast (Nat.floor_le ht).trans l
    have v : n < k+2 := by
      have : (n:ℝ) < (k:ℝ)+2 := by unfold k;linarith [Nat.lt_floor_add_one t]
      exact_mod_cast this
    simp only [Finset.mem_insert,Finset.mem_singleton,Nat.cast_inj]
    omega
  exact (Finset.card_le_card sub).trans Finset.card_le_two
#print axioms local_count

theorem full (i : ℕ) :
    R i ≤ (times ∩ Icc (R i:ℝ) (2*R i)).ncard := by
  let B := Finset.Icc (R i) (2*R i)
  have fin : (times ∩ Icc (R i:ℝ) (2*R i)).Finite := by
    refine ((Set.finite_Iic (2*R i)).image (fun n : ℕ => (n:ℝ))).subset ?_
    rintro x ⟨⟨j,n,_,_,rfl⟩,_,hi⟩
    exact ⟨n,by change n ≤ 2*R i; exact_mod_cast hi,rfl⟩
  have sub : (fun n : ℕ => (n:ℝ)) '' (B : Set ℕ) ⊆ times ∩ Icc (R i:ℝ) (2*R i) := by
    rintro _ ⟨n,hn,rfl⟩
    change n ∈ Finset.Icc (R i) (2*R i) at hn
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hn
    dsimp only
    exact ⟨⟨i,n,a,b,rfl⟩,by exact_mod_cast a,by exact_mod_cast b⟩
  have e := Set.ncard_le_ncard sub fin
  rw [Set.ncard_image_of_injective _ Nat.cast_injective,Set.ncard_coe_finset] at e
  unfold B at e
  rw [Nat.card_Icc] at e
  omega
#print axioms full

theorem empty {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, times ∩ Icc (a*(S i:ℝ)) (b*S i) = ∅ := by
  have mono : StrictMono R := strictMono_nat_of_lt_succ fun i => by
    rw [geometry.1.2];have h := grows i;unfold R;nlinarith [show 4 ≤ root i ^ 2 by nlinarith]
  obtain ⟨K,hK⟩ := exists_nat_gt (max (2/a) b)
  filter_upwards [eventually_ge_atTop K] with i hi
  have large : max (2/a) b < (root i:ℝ) :=
    hK.trans_le (by exact_mod_cast hi.trans (by have := grows i; omega))
  have p : (0:ℝ)<root i := by exact_mod_cast (show 0 < root i by have := grows i;omega)
  have l : 2*(R i:ℝ) < a*S i := by
    have c := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt large)
    unfold R S; push_cast
    nlinarith [mul_lt_mul_of_pos_right c (pow_pos p 2)]
  have u : b*(S i:ℝ) < R (i+1) := by
    have c := (le_max_right _ _).trans_lt large
    rw [geometry.1.2]
    unfold R S;push_cast
    nlinarith [mul_lt_mul_of_pos_right c (pow_pos p 3)]
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨j,n,lo,up,rfl⟩,h₁,h₂⟩
  rcases le_or_gt j i with h|h
  · have r : (n:ℝ) ≤ 2*R i := by exact_mod_cast (up.trans (Nat.mul_le_mul_left _ (mono.monotone h)))
    exact l.not_ge (h₁.trans r)
  · have r : (R (i+1):ℝ) ≤ n := by exact_mod_cast (mono.monotone h).trans lo
    exact u.not_ge (r.trans h₂)
#print axioms empty


theorem comparison {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (u : ℕ → ℕ) (choice : u = R ∨ u = S)
    (e : ℕ → H) (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (g : H) (weights : ∀ i, ‖⟪g,e i⟫_ℂ‖^2 = 1-Real.exp (-(u i:ℝ)⁻¹)^2)
    (v : times → H) (hv : ∀ t i, ⟪v t,e i⟫_ℂ = ⟪g,e i⟫_ℂ *
      ((Real.exp (-(u i:ℝ)⁻¹) ^ t.val : ℝ) : ℂ)) :
    SumFrame (fun t y => ‖⟪v t,y⟫_ℂ‖^2) ↔ u = R := by
  have p (i) : 0 < (u i:ℝ) := by
    have h : 0 < root i := by have := grows i;omega
    rcases choice with rfl|rfl
    · unfold R; positivity
    · unfold S; positivity
  have x := (show StrictMono (fun i => Real.exp (-(u i:ℝ)⁻¹)) ∧
      uniform (fun i => Real.exp (-(u i:ℝ)⁻¹)) from by
        rcases choice with rfl|rfl
        · exact geometry.2.2.1
        · exact geometry.2.2.2)
  have nn : ∀ t ∈ times, 0 ≤ t := by rintro t ⟨_,n,_,_,rfl⟩;positivity
  rw [Annuli.carleson times nn 2 local_count (fun i => Real.exp (-(u i:ℝ)⁻¹))
    (fun i => Real.exp_pos _) (fun i => Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (p i))))
    x.1 x.2 e orth dense g zero_lt_one zero_lt_one (fun i => by simp [weights i]) v hv]
  simp only [Real.log_exp,neg_neg,div_inv_eq_mul]
  constructor
  · rintro ⟨a,b,c,ha,_,hc,h⟩
    rcases choice with rfl|rfl
    · rfl
    obtain ⟨i,hi,he⟩ := (h.and (empty (b:=b) ha)).exists
    simp [he] at hi
    exact (hc.not_ge hi).elim
  · rintro rfl
    refine ⟨1,2,1,zero_lt_one,by norm_num,zero_lt_one,Eventually.of_forall fun i => ?_⟩
    rw [one_mul,← div_eq_inv_mul,one_le_div (p i)]
    exact_mod_cast full i
#print axioms comparison

end
end Sampling.Separated
