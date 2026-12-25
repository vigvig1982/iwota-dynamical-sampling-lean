import Progress
open MeasureTheory Set
open scoped InnerProductSpace
namespace Sampling.Background
noncomputable section

def d : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | k+1, x => fun i => d k x (i+1) - d k x i

theorem delta_add (k : ℕ) (x y : ℕ → ℂ) (i : ℕ) :
    d k (fun j => x j+y j) i = d k x i + d k y i := by
  induction k generalizing i with
  | zero => simp [d]
  | succ k ih => simp only [d,ih]; abel
#print axioms delta_add

theorem isolated (k i : ℕ) (u : ℕ → ℂ)
    (quiet : ∀ j, i < j → j ≤ i+k → u j = 0) :
    d k u i = (-1:ℂ)^k * u i := by
  induction k generalizing i with
  | zero => simp [d]
  | succ k ih =>
    simp only [d]
    rw [ih (i+1) (by intros;apply quiet <;> omega),ih i (by intros;apply quiet <;> omega),
      quiet (i+1) (by omega) (by omega),pow_succ]
    ring
#print axioms isolated

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
theorem next (β : ℝ) (k : ℕ) (f : ℝ → H) (x : ℝ) :
    difference β (k+1) f x = difference β k f (x+β) - difference β k f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (fun t => f (t+β)-f t)
#print axioms next

def bin (β : ℝ) (A : ℝ → H →L[ℝ] ℂ) (f : ℝ → H) (i : ℕ) :=
  ∫ t in (0:ℝ)..β, A t (f (i*β+t))

theorem integrate (β : ℝ) (A : ℝ → H →L[ℝ] ℂ) (f : ℝ → H)
    (hf : ∀ i : ℕ, IntervalIntegrable (fun t => A t (f (i*β+t))) volume 0 β)
    (k i : ℕ) :
    let F := fun (j : ℕ) (t : ℝ) => A t (difference β k f (j*β+t))
    IntervalIntegrable (F i) volume 0 β ∧ d k (bin β A f) i = ∫ t in (0:ℝ)..β, F i t := by
  induction k generalizing i with
  | zero => exact ⟨hf i,by simp [d,bin,difference]⟩
  | succ k ih =>
    dsimp only
    have a := ih (i+1)
    have b := ih i
    have step (t : ℝ) : A t (difference β (k+1) f (i*β+t)) =
        A t (difference β k f ((↑(i+1:ℕ):ℝ)*β+t))- A t (difference β k f (i*β+t)) := by
      rw [next,map_sub,Nat.cast_succ,show ((i:ℝ)+1)*β+t=i*β+t+β by ring]
    simp_rw [step]
    refine ⟨a.1.sub b.1,?_⟩
    simp only [d]
    rw [a.2,b.2,intervalIntegral.integral_sub a.1 b.1]
#print axioms integrate

theorem estimate (k i : ℕ) {β M G B σ : ℝ} (hb : 0 ≤ β)
    (hm : 0 ≤ M) (hg : 0 ≤ G) (A : ℝ → H →L[ℝ] ℂ)
    (op : ∀ t ∈ Icc 0 β, ∀ v, ‖A t v‖ ≤ M*G*‖v‖)
    (f : ℕ → ℝ → H)
    (hf : ∀ j : ℕ, IntervalIntegrable (fun t => A t (f 0 (j*β+t))) volume 0 β)
    (der : ∀ j < k, ∀ t ∈ Icc (i*β) (i*β+k*β+β), HasDerivAt (f j) (f (j+1) t) t)
    (bound : ∀ t ∈ Icc (i*β) (i*β+k*β+β), ‖f k t‖ ≤ B)
    (u e : ℕ → ℂ) (quiet : ∀ j, i < j → j ≤ i+k → u j = 0)
    (noise : ∀ j, ‖e j‖ ≤ 2*σ) :
    let b := bin β A (f 0)
    ‖d k b i‖ ≤ M*G*β^(k+1)*B ∧ ‖d k e i‖ ≤ 2^(k+1)*σ ∧
    ‖(-1:ℂ)^k * d k (fun j => u j+b j+e j) i - u i‖ ≤ M*G*β^(k+1)*B + 2^(k+1)*σ := by
  intro b
  have bg : ‖d k b i‖ ≤ M*G*β^(k+1)*B := by
    unfold b
    rw [(integrate β A (f 0) hf k i).2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M*G*(B*β^k)) ?_).trans ?_
    · intro t ht
      rw [uIoc_of_le hb] at ht
      have sub : Icc (i*β+t) (i*β+t+k*β) ⊆ Icc (i*β) (i*β+k*β+β) :=
        Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
      exact (op t ⟨ht.1.le,ht.2⟩ _).trans
        (mul_le_mul_of_nonneg_left (smooth_difference k f hb _ B
          (fun j hj s hs => der j hj s (sub hs)) (fun s hs => bound s (sub hs))) (mul_nonneg hm hg))
    · rw [sub_zero,abs_of_nonneg hb,pow_succ]; exact le_of_eq (by ring)
  have en : ‖d k e i‖ ≤ 2^(k+1)*σ := by
    rw [pow_succ,mul_assoc]
    exact noise_difference (fun n => d n e) (2*σ) (by simpa only [d] using noise)
      (by intros; rfl) k i
  refine ⟨bg,en,?_⟩
  rw [delta_add,delta_add,isolated k i u quiet,mul_add,mul_add,← mul_assoc,← mul_pow,
    show (-1:ℂ)*(-1) = 1 by norm_num,one_pow,one_mul,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  simpa [norm_mul] using add_le_add bg en
#print axioms estimate

theorem sensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) (g v : V) {M : ℝ} (h : ‖T‖ ≤ M) :
    ‖⟪g,T v⟫_ℂ‖ ≤ M*‖g‖*‖v‖ := by
  apply (norm_inner_le_norm _ _).trans
  rw [mul_comm M,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
#print axioms sensor
end
end Sampling.Background
