import Scales

open Set Filter Topology
open scoped InnerProductSpace lp
open Sampling.Scales
namespace Sampling.Blocks
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Right endpoints z give the translates, including partial windows at zero. -/
def adj (N z i : ℕ) : Prop := z ∈ Finset.Ico i (i+N)
instance adjDec (N z i : ℕ) : Decidable (adj N z i) := by unfold adj; infer_instance

def ends (N : ℕ) (S : Finset ℕ) := S.biUnion fun i => Finset.Ico i (i+N)
def piece (N : ℕ) (S : Finset ℕ) (z : ℕ) := S.filter (adj N z)

theorem overlap (N : ℕ) (S : Finset ℕ) {i j : ℕ} (hi : i ∈ S) :
    ((ends N S).filter (fun z => adj N z i ∧ adj N z j)).card =
      N - offset i j := by
  have eq : (ends N S).filter (fun z => adj N z i ∧ adj N z j) =
      Finset.Ico i (i+N) ∩ Finset.Ico j (j+N) := by
    ext z
    rw [Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h => h.2,fun h => ⟨Finset.mem_biUnion.mpr ⟨i,hi,h.1⟩,h⟩⟩
  rw [eq,Finset.Ico_inter_Ico,Nat.card_Ico]
  unfold offset
  omega

theorem repeat_mass (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ ends N S, ∑ i ∈ piece N S z, f i) = N * ∑ i ∈ S, f i := by
  simp only [piece,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have card : ((ends N S).filter (fun z => adj N z i)).card = N := by
    simpa [offset] using (overlap (j:=i) N S hi)
  rw [card]

def entry (y : ℕ → Y) (i j : ℕ) := (⟪y i,y j⟫_ℂ).re
theorem expand (S : Finset ℕ) (y : ℕ → Y) :
    ‖∑ i ∈ S, y i‖^2 = ∑ i ∈ S, ∑ j ∈ S, entry y i j := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (∑ i ∈ S, y i))
  rw [Finset.sum_comm]
  simpa only [entry,sum_inner,inner_sum,Complex.re_sum,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re] using h.symm

theorem count_pairs (N : ℕ) (S : Finset ℕ) (y : ℕ → Y) :
    (∑ z ∈ ends N S, ‖∑ i ∈ piece N S z, y i‖^2) =
      ∑ i ∈ S, ∑ j ∈ S, ((N - offset i j : ℕ):ℝ) * entry y i j := by
  have toSum (z : ℕ) :
      ‖∑ i ∈ piece N S z, y i‖^2 =
       ∑ i ∈ S, ∑ j ∈ S, if adj N z i ∧ adj N z j then entry y i j else 0 := by
    rw [expand,piece,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : adj N z i <;> simp [h,Finset.sum_filter]
  simp_rw [toSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlap N S hi]

theorem schur (S : Finset ℕ) (f b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (sm : Summable b) :
    (∑ i ∈ S, ∑ j ∈ S, f i * f j * b (offset i j)) ≤
      (2 * ∑' d, b d) * ∑ i ∈ S, f i ^ 2 := by
  let g (i j : ℕ) := f i ^ 2 * b (offset i j)
  have u : ∑ i ∈ S, ∑ j ∈ S, g i j ≤ (2 * ∑' d, b d) * ∑ i ∈ S, f i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold g
    rw [← Finset.mul_sum,mul_comm (2 * ∑' d, b d)]
    exact mul_le_mul_of_nonneg_left (row S i b hb sm) (sq_nonneg _)
  have t (i j : ℕ) : f i*f j*b (offset i j) ≤ (g i j + g j i)/2 := by
    unfold g
    rw [show offset j i = offset i j from Nat.add_comm _ _, ← add_mul]
    have h : f i*f j ≤ (f i^2 + f j^2)/2 := by nlinarith [sq_nonneg (f i - f j)]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h (hb _)
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t i j).trans
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => g j i)]
  linarith



def moment (b : ℕ → ℝ) := 2 * ∑' d : ℕ, (d:ℝ)*b d
def localFloor (N : ℕ) (a : ℝ) (b : ℕ → ℝ) := ((N:ℝ)*a - moment b)/N

theorem assembly (N : ℕ) (hn : 0 < N) (S : Finset ℕ) (y : ℕ → Y)
    (f b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (sm : Summable b)
    (fm : Summable fun d : ℕ => (d:ℝ)*b d)
    (edges : ∀ i ∈ S, ∀ j ∈ S, |entry y i j| ≤ f i * f j * b (offset i j))
    (a : ℝ)
    (localTest : ∀ z : ℕ, a * (∑ i ∈ piece N S z, f i ^ 2) ≤
      ‖∑ i ∈ piece N S z, y i‖^2) :
    localFloor N a b * (∑ i ∈ S, f i^2) ≤ ‖∑ i ∈ S, y i‖^2 ∧
      ‖∑ i ∈ S, y i‖^2 ≤ (2 * ∑' d, b d) * ∑ i ∈ S, f i^2 := by
  have t := Finset.sum_le_sum (s:=ends N S) fun z _ => localTest z
  rw [← Finset.mul_sum,repeat_mass,count_pairs] at t
  rw [expand]
  constructor
  · have point (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
        ((N - offset i j : ℕ):ℝ) * entry y i j ≤
        (N:ℝ)*entry y i j + f i * f j * ((offset i j:ℝ)*b (offset i j)) := by
      let d := offset i j
      have le : ((N-d:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast (show N-d ≤ N by omega)
      have k : (N:ℝ) ≤ ((N-d:ℕ):ℝ) + d := by exact_mod_cast (show N ≤ N-d+d by omega)
      have bound := mul_le_mul (show (N:ℝ)-((N-d:ℕ):ℝ) ≤ d by linarith)
        (edges i hi j hj) (abs_nonneg _) (Nat.cast_nonneg _)
      have loss := mul_le_mul_of_nonneg_left (neg_le_abs (entry y i j)) (sub_nonneg.mpr le)
      unfold d at *
      linarith
    have added := t.trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      point i hi j hj)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at added
    have er := schur S f (fun d => (d:ℝ)*b d) (fun d => mul_nonneg (Nat.cast_nonneg _) (hb _)) fm
    unfold localFloor moment
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < (N:ℝ))]
    linarith
  apply le_trans _ (schur S f b hb sm)
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    (le_abs_self _).trans (edges i hi j hj)

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

def trialSet (P : ℕ → Set H) : Set H :=
  {x | ∃ (S : Finset ℕ) (u : ℕ → H), (∀ i ∈ S, u i ∈ P i) ∧ ∑ i ∈ S, u i = x}

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem total_energy (P : ℕ → Set H) (v : I → H) (A : ℕ → H → ℓ²(I,ℂ))
    (coords : ∀ i x, x ∈ P i → ∀ t, A i x t = ⟪v t,x⟫_ℂ)
    (S : Finset ℕ) (u : ℕ → H) (mem : ∀ i ∈ S, u i ∈ P i) :
    HasSum (fun t => ‖⟪v t,∑ i ∈ S, u i⟫_ℂ‖^2) (‖∑ i ∈ S, A i (u i)‖^2) := by
  let y := ∑ i ∈ S, A i (u i)
  have eq (t : I) : y t = ⟪v t,∑ i ∈ S, u i⟫_ℂ := by
    unfold y
    rw [lp.coeFn_sum,Finset.sum_apply,inner_sum]
    exact Finset.sum_congr rfl fun i hi => coords i (u i) (mem i hi) t
  have hs := lp.hasSum_norm (by norm_num) y
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, eq] using hs



/-- With square-summable measurements on individual blocks, an
off-diagonal envelope with finite first moment turns one width of
uniform lower tests into a frame criterion for the original family. -/
theorem frame_iff (P : ℕ → Set H) (hd : Dense (trialSet P))
    (pyth : ∀ (S : Finset ℕ) (u : ℕ → H), (∀ i ∈ S, u i ∈ P i) →
      ‖∑ i ∈ S, u i‖^2 = ∑ i ∈ S, ‖u i‖^2)
    (v : I → H) (A : ℕ → H → ℓ²(I,ℂ))
    (coords : ∀ i x, x ∈ P i → ∀ t, A i x t = ⟪v t,x⟫_ℂ)
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (sm : Summable b)
    (fm : Summable fun d : ℕ => (d:ℝ)*b d)
    (edges : ∀ i j x y, x ∈ P i → y ∈ P j →
      ‖⟪A i x,A j y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ * b (offset i j)) :
    SumFrame (fun t x => ‖⟪v t,x⟫_ℂ‖^2) ↔
      ∃ (N : ℕ) (a : ℝ), 0 < N ∧ moment b < (N:ℝ)*a ∧
      ∀ (k : ℕ) (S : Finset ℕ) (u : ℕ → H), S ⊆ Finset.Ico k (k+N) →
        (∀ i ∈ S, u i ∈ P i) →
        a * (∑ i ∈ S, ‖u i‖^2) ≤ ∑' t, ‖⟪v t,∑ i ∈ S, u i⟫_ℂ‖^2 := by
  constructor
  · rintro ⟨a,B,ha,_,bounds⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (moment b/a))
    have pos : 0 < N := by exact_mod_cast ((le_max_left _ _).trans_lt hN)
    refine ⟨N,a,pos,(div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hN),?_⟩
    intro k S u _ hu
    rw [← pyth S u hu]
    exact (bounds _).2.1
  rintro ⟨N,a,hn,gt,test⟩
  let l := localFloor N a b
  let B := (2 * ∑' d, b d) + 1
  have hl : 0 < l := div_pos (sub_pos.mpr gt) (by positivity)
  have hp : 0 < B := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (tsum_nonneg hb)) one_pos
  have full (x : H) (h : x ∈ trialSet P) :
      Summable (fun t => ‖⟪v t,x⟫_ℂ‖^2) ∧
      l * ‖x‖^2 ≤ ∑' t, ‖⟪v t,x⟫_ℂ‖^2 ∧
      (∑' t, ‖⟪v t,x⟫_ℂ‖^2) ≤ B * ‖x‖^2 := by
    obtain ⟨S,u,mem,rfl⟩ := h
    have hs := total_energy P v A coords S u mem
    refine ⟨hs.summable,?_⟩
    rw [hs.tsum_eq,pyth S u mem]
    let y := fun i => A i (u i)
    have bound : ∀ i ∈ S, ∀ j ∈ S,
        |entry y i j| ≤ ‖u i‖ * ‖u j‖ * b (offset i j) :=
      fun i hi j hj => (Complex.abs_re_le_norm _).trans (edges i j _ _ (mem i hi) (mem j hj))
    have loc (z : ℕ) :
        a * (∑ i ∈ piece N S z, ‖u i‖^2) ≤ ‖∑ i ∈ piece N S z, y i‖^2 := by
      have sub : piece N S z ⊆ Finset.Ico (z+1-N) (z+1-N+N) := by
        intro i hi
        obtain ⟨p,q⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).2
        rw [Finset.mem_Ico]
        omega
      have hm : ∀ i ∈ piece N S z, u i ∈ P i :=
        fun i hi => mem i (Finset.mem_filter.mp hi).1
      exact (test _ _ u sub hm).trans_eq (total_energy P v A coords _ u hm).tsum_eq
    have e := assembly N hn S y (fun i => ‖u i‖) b hb sm fm bound a loc
    exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith)
      (Finset.sum_nonneg fun i _ => sq_nonneg _))⟩
  let C := fun i => (innerSL ℂ (v i)).restrictScalars ℝ
  apply (dense_cut_iff C _ hd).mpr
  refine ⟨l/2,B,half_pos hl,hp,?_,?_⟩
  · intro F x hx
    exact ((full x hx).1.sum_le_tsum F (fun i _ => sq_nonneg _)).trans (full x hx).2.2
  intro x hx
  by_cases h : x = 0
  · exact ⟨∅,by simp [cut,h]⟩
  have lt : l/2*‖x‖^2 < ∑' t, ‖⟪v t,x⟫_ℂ‖^2 :=
    (mul_lt_mul_of_pos_right (half_lt_self hl)
      (pow_pos (norm_pos_iff.mpr h) 2)).trans_le (full x hx).2.1
  obtain ⟨F,hf⟩ := ((full x hx).1.hasSum.eventually (lt_mem_nhds lt)).exists
  exact ⟨F,hf.le⟩

#print axioms overlap
#print axioms repeat_mass
#print axioms expand
#print axioms count_pairs
#print axioms schur
#print axioms assembly
#print axioms total_energy
#print axioms frame_iff
end
end Sampling.Blocks
