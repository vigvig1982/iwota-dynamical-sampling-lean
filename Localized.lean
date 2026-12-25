import Columns
open Filter Set Topology
open scoped InnerProductSpace lp
open Sampling.Scales Sampling.Blocks Sampling.Columns
namespace Sampling.Localized
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def test (y : ℕ → Y) (r : ℕ → ℕ) (N : ℕ) (a : ℝ) : Prop :=
  ∀ k (S : Finset ℕ) (c : ℕ → ℂ), (∀ i ∈ S, r i ∈ Finset.Ico k (k+N)) →
    a * mass S c ≤ ‖mix y S c‖^2

def passes (y : ℕ → Y) (r : ℕ → ℕ) (cost : ℝ) : Prop :=
  ∃ (N : ℕ) (a : ℝ), 0 < N ∧ cost < (N:ℝ)*a ∧ test y r N a

theorem necessary {y : ℕ → Y} (h : Stable y) (r : ℕ → ℕ) (cost : ℝ) :
    passes y r cost := by
  obtain ⟨a,_,ha,_,bounds⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (cost/a))
  have pos : 0 < N := by exact_mod_cast ((le_max_left _ _).trans_lt hN)
  exact ⟨N,a,pos,(div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hN),
    fun _ S c _ => (bounds S c).1⟩

def fiber (S : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) := S.filter fun j => r j = i

theorem group {Z : Type*} [AddCommMonoid Z] (S : Finset ℕ) (r : ℕ → ℕ)
    (f : ℕ → Z) (K : Finset ℕ) :
    (∑ i ∈ K, ∑ j ∈ fiber S r i, f j) = ∑ j ∈ S with r j ∈ K, f j := by
  have e := Finset.sum_fiberwise_of_maps_to (g:=r) (s:=S.filter fun j => r j ∈ K)
    (t:=K) (fun _ h => (Finset.mem_filter.mp h).2) f
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i hi
  have eq : fiber S r i = (S.filter fun j => r j ∈ K).filter fun j => r j = i := by
    ext j
    simp only [fiber,Finset.mem_filter]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨h,h' ▸ hi⟩,h'⟩
    exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]

def edge (y : ℕ → Y) (r : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i j (U V : Finset ℕ) c, (∀ p ∈ U, r p = i) → (∀ q ∈ V, r q = j) →
    ‖⟪mix y U c,mix y V c⟫_ℂ‖ ≤ Real.sqrt (mass U c) * Real.sqrt (mass V c) * b (offset i j)

theorem sufficient {y : ℕ → Y} (r : ℕ → ℕ) (b : ℕ → ℝ)
    (nn : ∀ d, 0 ≤ b d) (sm : Summable b) (fm : Summable fun d : ℕ => (d:ℝ)*b d)
    (bound : edge y r b) (ok : passes y r (moment b)) : Stable y := by
  obtain ⟨N,a,hn,hgt,loc⟩ := ok
  refine ⟨localFloor N a b,2 * (∑' d, b d)+1,
    div_pos (sub_pos.mpr hgt) (by positivity),
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (tsum_nonneg nn)) one_pos,?_⟩
  intro S c
  let R := S.image r
  let f := fun i => Real.sqrt (mass (fiber S r i) c)
  let z := fun i => mix y (fiber S r i) c
  have hm (K : Finset ℕ) :
      ∑ i ∈ K, (f i)^2 = mass (S.filter fun j => r j ∈ K) c := by
    simp only [f,Real.sq_sqrt (mass_nn _ _)]
    exact group S r (fun j => ‖c j‖^2) K
  have hz (K : Finset ℕ) :
      ∑ i ∈ K, z i = mix y (S.filter fun j => r j ∈ K) c :=
    group S r (fun j => c j • y j) K
  have aux (i : ℕ) : ∀ p ∈ fiber S r i, r p = i :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hE (i : ℕ) (_ : i ∈ R) (j : ℕ) (_ : j ∈ R) :
      |entry z i j| ≤ f i * f j * b (offset i j) :=
    (Complex.abs_re_le_norm _).trans (bound i j _ _ c (aux i) (aux j))
  have hL (w : ℕ) : a * (∑ i ∈ piece N R w, f i ^ 2) ≤
      ‖∑ i ∈ piece N R w, z i‖^2 := by
    rw [hm,hz]
    apply loc (w+1-N)
    intro i hi
    obtain ⟨p,q⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    rw [Finset.mem_Ico]
    omega
  have all := assembly N hn R z f b nn sm fm hE a hL
  have eq : (S.filter fun j => r j ∈ R) = S :=
    Finset.filter_true_of_mem fun _ hi => Finset.mem_image_of_mem r hi
  rw [hm,hz,eq] at all
  exact ⟨all.1,all.2.trans (mul_le_mul_of_nonneg_right (by linarith) (mass_nn _ _))⟩

theorem rectangle (y : ℕ → Y) (U V : Finset ℕ) (c : ℕ → ℂ) {B : ℝ}
    (hp : 0 ≤ B) (h : ∑ i ∈ U, ∑ j ∈ V, ‖⟪y i,y j⟫_ℂ‖^2 ≤ B^2) :
    ‖⟪mix y U c,mix y V c⟫_ℂ‖ ≤ Real.sqrt (mass U c)*Real.sqrt (mass V c)*B := by
  let a := fun p : ℕ × ℕ => ‖c p.1‖*‖c p.2‖
  let b := fun p : ℕ × ℕ => ‖⟪y p.1,y p.2⟫_ℂ‖
  let F := fun p : ℕ × ℕ => ⟪c p.1 • y p.1,c p.2 • y p.2⟫_ℂ
  have eq : ⟪mix y U c,mix y V c⟫_ℂ = ∑ p ∈ U ×ˢ V, F p := by
    simp only [mix,Finset.sum_product,sum_inner,inner_sum,F]
    exact Finset.sum_comm
  rw [eq]
  apply (norm_sum_le _ _).trans
  have en (p : ℕ × ℕ) : ‖F p‖ = a p * b p := by
    simp only [F,a,b,inner_smul_left,inner_smul_right,norm_mul,RCLike.norm_conj,mul_assoc]
    ring
  simp_rw [en]
  have ha : ∑ p ∈ U ×ˢ V, a p ^ 2 = mass U c * mass V c := by
    simp only [Finset.sum_product,a,mul_pow,mass,← Finset.mul_sum,← Finset.sum_mul]
  have hb : ∑ p ∈ U ×ˢ V, b p ^ 2 ≤ B^2 := by
    simpa only [Finset.sum_product,b] using h
  have lhs := Finset.sum_mul_sq_le_sq_mul_sq (U ×ˢ V) a b
  rw [ha] at lhs
  have hs := lhs.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg (mass_nn _ _) (mass_nn _ _)))
  have ht : (Real.sqrt (mass U c)*Real.sqrt (mass V c)*B)^2 = mass U c * mass V c * B^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (mass_nn _ _),Real.sq_sqrt (mass_nn _ _)]
  rw [← ht] at hs
  exact le_of_sq_le_sq hs (by positivity)

theorem adjacent (x y : Y) {m n M : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : 0 ≤ M)
    (hx : ‖x‖^2 ≤ M*m) (hy : ‖y‖^2 ≤ M*n) :
    ‖⟪x,y⟫_ℂ‖ ≤ Real.sqrt m*Real.sqrt n*M := by
  apply (norm_inner_le_norm x y).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hn]
  exact (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms necessary
#print axioms group
#print axioms sufficient
#print axioms rectangle
#print axioms adjacent
end
end Sampling.Localized
