import Separation

open Filter Topology Set
open scoped InnerProductSpace
namespace Sampling.Phases
noncomputable section

abbrev power (x : ℕ → ℂ) := fun n => ‖x n‖^2
def energy (x : ℕ → ℂ) := ∑' n, power x n
def extend (z : ℝ) (x : ℕ → ℂ) (c : ℂ) := fun n : ℕ => x n + (z:ℂ)^n * c
def filterAt (z : ℝ) (x : ℕ → ℂ) := fun n => x (n+1) - (z:ℂ)*x n

theorem two (a b : ℂ) : ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
#print axioms two

theorem bound {y : ℕ → ℂ} {p : ℕ → ℝ} (hp : Summable p)
    (h : ∀ n, ‖y n‖^2 ≤ p n) : Summable (power y) ∧ energy y ≤ ∑' n, p n := by
  have s : Summable (power y) := Summable.of_nonneg_of_le (fun i => sq_nonneg _) h hp
  exact ⟨s,s.tsum_le_tsum h hp⟩
#print axioms bound

theorem removal (z : ℝ) (hz : |z| < 1) (y : ℕ → ℂ) (s : Summable (power y)) :
    energy (filterAt z y) ≤ 4 * energy y := by
  have h := (summable_nat_add_iff 1).mpr s
  have b := bound (y:=filterAt z y) ((h.add s).mul_left 2) (fun n => by
    unfold filterAt
    rw [sub_eq_add_neg]
    refine (two _ _).trans ?_
    simp only [power,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have t : |z| * ‖y n‖ ≤ ‖y n‖ := mul_le_of_le_one_left (norm_nonneg _) hz.le
    gcongr)
  rw [tsum_mul_left, h.tsum_add s] at b
  unfold energy at *
  linarith [s.tsum_eq_zero_add,show 0 ≤ power y 0 from sq_nonneg _]
#print axioms removal

def Upper (x : ℕ → ℂ) (E B : ℝ) := Summable (power x) ∧ energy x ≤ B*E

theorem attach (z : ℝ) (hz : |z| < 1) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ (x : ℕ → ℂ) (E : ℝ), 0 ≤ E → Upper x E B →
      E ≤ A * energy (filterAt z x) → ∀ c : ℂ,
      Upper (extend z x c) (E+‖c‖^2) M ∧ E+‖c‖^2 ≤ K * energy (extend z x c) := by
  have h2 : |z|^2 < 1 := by nlinarith [abs_nonneg z]
  let m := (1-|z|^2)⁻¹
  have pm : 0 < m := inv_pos.mpr (by linarith)
  refine ⟨4*A+2+8*B*A,2*(B+m),by positivity,by positivity,?_⟩
  intro x E he hx hf c
  let y := extend z x c
  have g := (hasSum_geometric_of_lt_one (sq_nonneg |z|) h2).mul_right (‖c‖^2)
  have b := bound (y:=y) ((hx.1.add g.summable).mul_left 2) (fun n => by
    refine (two _ _).trans ?_
    simp only [power,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    )
  have eq : filterAt z y = filterAt z x := by
    funext n;unfold y filterAt extend;rw [pow_succ];ring
  have hv : 0 ≤ energy y := tsum_nonneg fun _ => sq_nonneg _
  have rx : E ≤ A*(4*energy y) := hf.trans (mul_le_mul_of_nonneg_left
    (eq ▸ removal z hz y b.1) ha.le)
  have init (w) (s : Summable (power w)) : ‖w 0‖^2 ≤ energy w :=
    s.le_tsum 0 (fun _ _ => sq_nonneg _)
  refine ⟨⟨b.1,?_⟩,?_⟩
  · have v := b.2
    rw [tsum_mul_left,hx.1.tsum_add g.summable,g.tsum_eq] at v
    change energy y ≤ 2*(energy x+m*‖c‖^2) at v
    change energy y ≤ _
    nlinarith [hx.2,mul_nonneg hb.le (sq_nonneg ‖c‖),mul_nonneg pm.le he]
  · have c0 : y 0 + -(x 0) = c := by simp [y,extend,add_comm]
    have f := two (y 0) (-x 0)
    rw [c0,norm_neg] at f
    change _ ≤ _ * energy y
    nlinarith [init y b.1,init x hx.1,hx.2,mul_le_mul_of_nonneg_left rx hb.le]
#print axioms attach

def x (i : ℕ) := 1 - (1/2:ℝ)^i/2
def t (i : ℕ) := x i^2
def grid := Set.range (fun n : ℕ => (n:ℝ))

theorem range_x (i : ℕ) : 1/2 ≤ x i ∧ x i < 1 ∧ x (i+1) = (1+x i)/2 := by
  have hi : (1/2:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold x
  rw [pow_succ]
  exact ⟨by linarith,by linarith [show 0 < (1/2:ℝ)^i by positivity],by ring⟩
#print axioms range_x

theorem range_t (i : ℕ) : 1/4 ≤ t i ∧ t i < 1 ∧ 1-t (i+1) ≤ 7/12*(1-t i) := by
  obtain ⟨a,b,c⟩ := range_x i
  unfold t
  rw [c]
  exact ⟨by nlinarith,by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le)]⟩
#print axioms range_t

theorem tail : Separated.uniform x ∧ StrictMono t ∧ Separated.uniform t := by
  constructor
  · exact (Separated.carleson x (fun i => by linarith [(range_x i).1])
      (fun i => (range_x i).2.1) (fun i => by
        unfold Separated.q; rw [(range_x i).2.2];linarith [(range_x i).2.1])).2
  · exact Separated.carleson t (fun i => by linarith [(range_t i).1])
      (fun i => (range_t i).2.1) (fun i => by
        unfold Separated.q; linarith [(range_t i).2.1,(range_t i).2.2])
#print axioms tail

theorem local_count (t : ℝ) (ht : 0 ≤ t) (F : Finset ℝ)
    (h : (F : Set ℝ) ⊆ grid ∩ Icc t (t+1)) : F.card ≤ 2 := by
  classical
  let k := ⌊t⌋₊
  have sub : F ⊆ {(k:ℝ),((k+1:ℕ):ℝ)} := by
    intro x hx
    obtain ⟨⟨n,rfl⟩,l,u⟩ := h hx
    dsimp only at l u
    have a : k ≤ n := by exact_mod_cast (Nat.floor_le ht).trans l
    have v : n < k+2 := by
      have : (n:ℝ) < (k:ℝ)+2 := by unfold k;linarith [Nat.lt_floor_add_one t]
      exact_mod_cast this
    simp only [Finset.mem_insert,Finset.mem_singleton,Nat.cast_inj]
    omega
  exact (Finset.card_le_card sub).trans Finset.card_le_two
#print axioms local_count


theorem covered (i : ℕ) :
    1 ≤ -Real.log (t i) * ((grid ∩ Icc (1/(-Real.log (t i))) (10/(-Real.log (t i)))).ncard : ℝ) := by
  let s := -Real.log (t i)
  have p : 0 < t i := by linarith [(range_t i).1]
  have ps : 0 < s := neg_pos.mpr (Real.log_neg p (range_t i).2.1)
  have small : s ≤ 4 := by
    have a := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at a
    exact a.trans (by linarith [show (t i)⁻¹ ≤ 4 by rw [inv_le_iff_one_le_mul₀ p];linarith [(range_t i).1]])
  let k := ⌈1/s⌉₊
  let B := Finset.Icc k (2*k)
  have l : 1/s ≤ (k:ℝ) := Nat.le_ceil _
  have u : 2*(k:ℝ) ≤ 10/s := by
    have v : (k:ℝ) < 1/s+1 := Nat.ceil_lt_add_one (by positivity)
    rw [le_div_iff₀ ps]
    have e := mul_lt_mul_of_pos_right v ps
    rw [add_mul,div_mul_cancel₀ _ ps.ne'] at e
    linarith
  have sub : (fun n : ℕ => (n:ℝ)) '' (B : Set ℕ) ⊆ grid ∩ Icc (1/s) (10/s) := by
    rintro _ ⟨n,hn,rfl⟩
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp (show n ∈ Finset.Icc k (2*k) from hn)
    dsimp only
    exact ⟨⟨n,rfl⟩,l.trans (Nat.cast_le.mpr a),le_trans (by exact_mod_cast b) u⟩
  have e := Set.ncard_le_ncard sub (Annuli.windows_finite grid
    (by rintro _ ⟨n,rfl⟩;positivity) 2 local_count _ _)
  rw [Set.ncard_image_of_injective _ Nat.cast_injective,Set.ncard_coe_finset] at e
  unfold B at e
  rw [Nat.card_Icc] at e
  rw [mul_comm,← div_le_iff₀ ps]
  exact l.trans (Nat.cast_le.mpr (by change k ≤ (grid ∩ Icc (1/s) (10/s)).ncard;omega))
#print axioms covered

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
def readings (v : ℕ → H) (y : H) (n : ℕ) := ⟪v n,y⟫_ℂ

theorem basis (e : ℕ → H) (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (g : H) {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (weights : ∀ i, l*(1-t i^2) ≤ ‖⟪g,e i⟫_ℂ‖^2 ∧ ‖⟪g,e i⟫_ℂ‖^2 ≤ u*(1-t i^2))
    (v : ℕ → H) (hv : ∀ n i, ⟪v n,e i⟫_ℂ = ⟪g,e i⟫_ℂ * (t i:ℂ)^n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ y, Upper (readings v y) (‖y‖^2) B ∧
      ‖y‖^2 ≤ A * energy (readings v y) := by
  let E : ℕ ≃ grid := Equiv.ofInjective _ (Nat.cast_injective (R:=ℝ))
  have vE : ∀ j : grid, ∀ i, ⟪v (E.symm j),e i⟫_ℂ =
      ⟪g,e i⟫_ℂ * ((t i ^ j.val : ℝ) : ℂ) := by
    intro j i
    obtain ⟨n,rfl⟩ := E.surjective j
    rw [E.symm_apply_apply,hv]
    change _ = _ * ((t i ^ (n:ℝ) : ℝ) : ℂ)
    rw [Real.rpow_natCast,Complex.ofReal_pow]
  obtain ⟨a,B,ha,hB,c⟩ := (Annuli.carleson grid
    (by rintro _ ⟨n,rfl⟩;positivity) 2 local_count t
    (fun i => by linarith [(range_t i).1]) (fun i => (range_t i).2.1)
    tail.2.1 tail.2.2 e orth dense g hl hu weights (fun j => v (E.symm j)) vE).mpr
      ⟨1,10,1,by norm_num,by norm_num,by norm_num,Eventually.of_forall covered⟩
  refine ⟨a⁻¹,B,inv_pos.mpr ha,hB,fun y => ?_⟩
  obtain ⟨s,L,U⟩ := c y
  let f := fun j => ‖⟪v (E.symm j),y⟫_ℂ‖^2
  have eq : power (readings v y) = f ∘ E := by ext n;simp [f,power,readings]
  unfold Upper energy
  rw [eq,Function.comp_def,E.tsum_eq f]
  exact ⟨⟨E.summable_iff.mpr s,U⟩,(le_inv_mul_iff₀ ha).mpr L⟩
#print axioms basis

def diff (z : ℝ) (v : ℕ → H) := fun n => v (n+1) - (z:ℂ) • v n
def nice (e v : ℕ → H) := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    (∀ i, l*(1-t i^2) ≤ ‖⟪v 0,e i⟫_ℂ‖^2 ∧ ‖⟪v 0,e i⟫_ℂ‖^2 ≤ u*(1-t i^2)) ∧
    (∀ n i, ⟪v n,e i⟫_ℂ = ⟪v 0,e i⟫_ℂ * (t i:ℂ)^n)

theorem gap {z : ℝ} (hz : z < 1) (hne : ∀ i, t i ≠ z) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ |t i-z| := by
  have lim : Tendsto t atTop (𝓝 1) := by
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    unfold t x
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub (a.div_const 2)).pow 2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (Ioi_mem_nhds (show (1+z)/2 < 1 by linarith)))
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.range (N+1)) (fun i => |t i-z|)
    ⟨N,by simp⟩
  refine ⟨min |t k-z| ((1-z)/2),lt_min (abs_pos.mpr (sub_ne_zero.mpr (hne _))) (by linarith),?_⟩
  intro i
  rcases le_total i N with a|a
  · exact (min_le_left _ _).trans (hk i (Finset.mem_range.mpr (by omega)))
  · exact (min_le_right _ _).trans (by linarith [hN i a,le_abs_self (t i-z)])
#print axioms gap

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem filtered {e v : ℕ → H} (hv : nice e v) {z : ℝ} (hz : |z| < 1)
    (hne : ∀ i, t i ≠ z) : nice e (diff z v) := by
  obtain ⟨l,u,hl,hu,w,h⟩ := hv
  obtain ⟨d,hd,b⟩ := gap (lt_of_le_of_lt (le_abs_self _) hz) hne
  have eq (n i) : ⟪diff z v n,e i⟫_ℂ = ⟪v 0,e i⟫_ℂ * ((t i:ℂ)-z) * (t i:ℂ)^n := by
    unfold diff
    rw [inner_sub_left,inner_smul_left,h,h n i,pow_succ]
    simp only [Complex.conj_ofReal]
    ring
  refine ⟨l*d^2,u*4,by positivity,by positivity,?_,?_⟩
  · intro i
    rw [eq,pow_zero,mul_one,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    have h2 : |t i-z| ≤ 2 := abs_le.mpr (by
      obtain ⟨a,c⟩ := abs_lt.mp hz
      constructor <;> linarith [(range_t i).1,(range_t i).2.1])
    have p : 0 ≤ 1-t i^2 := by nlinarith [(range_t i).1,(range_t i).2.1]
    constructor
    · rw [mul_right_comm]
      exact mul_le_mul (w i).1 (pow_le_pow_left₀ hd.le (b i) 2) (sq_nonneg _) (sq_nonneg _)
    · rw [mul_right_comm u]
      exact mul_le_mul (w i).2 (by nlinarith [abs_nonneg (t i-z)]) (sq_nonneg _) (by positivity)
  · intro n i; rw [eq,eq 0,pow_zero,mul_one]
#print axioms filtered

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem signal (z : ℝ) (v : ℕ → H) (y : H) :
    readings (diff z v) y = filterAt z (readings v y) := by
  funext n
  simp only [diff,readings,filterAt,inner_sub_left,inner_smul_left,Complex.conj_ofReal]
#print axioms signal

def stable {Y : Type*} (m : Y → ℕ → ℂ) (E : Y → ℝ) :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ y, Upper (m y) (E y) B ∧ E y ≤ A*energy (m y)

theorem adjoin_mode {Y : Type*} {m : Y → ℕ → ℂ} {E : Y → ℝ} (pos : ∀ y, 0 ≤ E y)
    (h : stable m E) {z : ℝ} (hz : |z| < 1)
    (hf : stable (fun y => filterAt z (m y)) E) :
    stable (fun p : Y × ℂ => extend z (m p.1) p.2) (fun p => E p.1 + ‖p.2‖^2) := by
  obtain ⟨_,B,_,hb,w⟩ := h
  obtain ⟨A,_,ha,_,f⟩ := hf
  obtain ⟨K,M,hk,hm,d⟩ := attach z hz ha hb
  exact ⟨K,M,hk,hm,fun p => d _ _ (pos p.1) (w p.1).1 (f p.1).2 p.2⟩
#print axioms adjoin_mode

variable {e v : ℕ → H}
theorem single (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hv : nice e v) {z : ℝ} (hz : |z| < 1) (hne : ∀ i, t i ≠ z) :
    stable (fun p : H × ℂ => extend z (readings v p.1) p.2)
      (fun p => ‖p.1‖^2+‖p.2‖^2) := by
  apply adjoin_mode (m:=readings v) (E:=fun y => ‖y‖^2) (fun _ => sq_nonneg _) _ hz
  · obtain ⟨_,_,l,u,w,h⟩ := filtered hv hz hne
    simp_rw [← signal]
    exact basis e orth dense _ l u w _ h
  · obtain ⟨_,_,l,u,w,h⟩ := hv
    exact basis e orth dense _ l u w _ h
#print axioms single

def pair (a b : ℝ) (v : ℕ → H) (p : (H × ℂ) × ℂ) :=
  extend b (extend a (readings v p.1.1) p.1.2) p.2
def mass (p : (H × ℂ) × ℂ) := ‖p.1.1‖^2 + ‖p.1.2‖^2 + ‖p.2‖^2

theorem distinct (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hv : nice e v) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (na : ∀ i, t i ≠ a) (nb : ∀ i, t i ≠ b) (ne : a ≠ b) :
    stable (pair a b v) mass := by
  apply adjoin_mode (E:=fun p : H × ℂ => ‖p.1‖^2+‖p.2‖^2)
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (single orth dense hv ha na) hb
  obtain ⟨A,B,hA,hB,f⟩ := single orth dense (filtered hv hb nb) ha na
  let m := |a-b|^2
  have hm : 0 < m := pow_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) 2
  refine ⟨(1+m⁻¹)*A,(1+m)*B,by positivity,by positivity,?_⟩
  rintro ⟨y,c⟩
  have eq : filterAt b (extend a (readings v y) c) =
      extend a (readings (diff b v) y) (((a:ℂ)-b)*c) := by
    rw [signal]
    funext n
    unfold filterAt extend
    rw [pow_succ]
    ring
  dsimp only
  rw [eq]
  specialize f (y,((a:ℂ)-b)*c)
  dsimp only at f
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_pow,Complex.ofReal_sub] at f
  have p : ‖y‖^2 + m*‖c‖^2 ≤ (1+m)*(‖y‖^2+‖c‖^2) := by
    nlinarith [mul_nonneg hm.le (sq_nonneg ‖y‖),sq_nonneg ‖c‖]
  have q : ‖y‖^2+‖c‖^2 ≤ (1+m⁻¹)*(‖y‖^2+m*‖c‖^2) := by
    rw [add_mul,one_mul,mul_add,inv_mul_cancel_left₀ hm.ne']
    nlinarith [mul_nonneg hm.le (sq_nonneg ‖c‖),mul_nonneg (inv_pos.mpr hm).le (sq_nonneg ‖y‖)]
  refine ⟨⟨f.1.1,f.1.2.trans ?_⟩,q.trans ?_⟩
  · rw [mul_comm (1+m),mul_assoc]
    exact mul_le_mul_of_nonneg_left p hB.le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left f.2 (by positivity)
#print axioms distinct

theorem comparison (orth : Orthonormal ℂ e)
    (dense : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hv : nice e v) {r : ℝ} (p : 0 < r) (l : r < 1) (avoid : ∀ i, x i ≠ r) :
    ‖(-(r:ℂ))‖ = ‖Complex.I*r‖ ∧
    (∀ n : ℕ, (-(r:ℂ))^(2*n) = (r:ℂ)^(2*n) ∧
      (Complex.I*r)^(2*n) = ((-(r^2):ℝ):ℂ)^n) ∧
    ¬stable (pair (r^2) (r^2) v) mass ∧ stable (pair (r^2) (-(r^2)) v) mass := by
  have h : |r^2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)];nlinarith
  refine ⟨by simp, fun n => ?_,?_,distinct orth dense hv h (by simpa using h) ?_ ?_ (by nlinarith)⟩
  · simp [pow_mul,mul_pow,Complex.I_sq]
  · rintro ⟨A,_,_,_,f⟩
    have w := (f ((0,1),-1)).2
    have eq : pair (r^2) (r^2) v ((0,1),-1) = fun _ => 0 := by
      funext n;simp [pair,extend,readings]
    simp [eq,mass,energy,power] at w
    linarith
  · intro i;unfold t
    have := (range_x i).1
    rcases (avoid i).lt_or_gt with u|u <;> nlinarith
  · intro i;linarith [(range_t i).1,sq_nonneg r]
#print axioms comparison

end
end Sampling.Phases
