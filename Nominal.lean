import Progress
import Mathlib.Analysis.Complex.Trigonometric
open Filter Topology
namespace Sampling.Nominal
noncomputable section

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

theorem envelope (x y : ℝ) : ‖wave x-wave y‖ ≤ |x-y| := by
  have fac : wave x-wave y = wave y * (wave (x-y)-1) := by
    unfold wave
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [fac,norm_mul,show ‖wave y‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul,
    wave,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have u : |Real.sin ((x-y)/2)| ≤ |(x-y)/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
  linarith
#print axioms envelope

theorem slow (N : ℕ) : Tendsto (fun n : ℕ =>
    ‖wave (Real.sqrt (n+N:ℕ)) - wave (Real.sqrt n)‖) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ => norm_nonneg _)
    (fun n => envelope (Real.sqrt (n+N:ℕ)) (Real.sqrt n))
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨K,b⟩ := exists_nat_gt (((N:ℝ)/ε)^2)
  refine ⟨K,?_⟩
  intro n hn
  have h : (N:ℝ)/ε < Real.sqrt n := by
    exact (Real.lt_sqrt (by positivity)).mpr (b.trans_le (by exact_mod_cast hn))
  have l := (div_lt_iff₀ he).mp h
  rw [Real.dist_eq,sub_zero,abs_abs,Nat.cast_add,abs_of_nonneg
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (by simp : (n:ℝ)≤n+N)))]
  have hn' := Real.sqrt_nonneg (n:ℝ)
  have hs := Real.sqrt_nonneg ((n:ℝ)+N)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
    Real.sq_sqrt (show (0:ℝ) ≤ n+N by positivity)]
#print axioms slow

theorem visits {N : ℕ} (h : 0 < N) (θ ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ n ≥ K, ‖wave (Real.sqrt (n*N:ℕ))-wave θ‖ < ε := by
  classical
  obtain ⟨L,p⟩ := exists_nat_gt (((N:ℝ)/ε)^2)
  obtain ⟨j,hj⟩ := exists_nat_gt ((Real.sqrt ((K+L+1)*N:ℕ)-θ)/(2*Real.pi))
  let z := θ + (j:ℝ)*(2*Real.pi)
  have big : Real.sqrt ((K+L+1)*N:ℕ) < z := by
    unfold z; linarith [(div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hj]
  have hp : 0 < z := (Real.sqrt_nonneg _).trans_lt big
  have ex : ∃ n : ℕ, z ≤ Real.sqrt (n*N:ℕ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (z^2)
    exact ⟨n,(Real.le_sqrt hp.le (by positivity)).mpr
      (hn.le.trans (by exact_mod_cast Nat.le_mul_of_pos_right n h))⟩
  let n := Nat.find ex
  have lo : z ≤ Real.sqrt (n*N:ℕ) := Nat.find_spec ex
  have large : K+L+1 < n := by
    by_contra! q
    exact big.not_ge (lo.trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_right N q)))
  have before : Real.sqrt ((n-1)*N:ℕ) < z :=
    lt_of_not_ge (Nat.find_min ex (show n-1 < n by omega))
  have a : (N:ℝ)/ε < z := by
    apply lt_trans _ before
    rw [Real.lt_sqrt (by positivity)]
    exact p.trans_le (by exact_mod_cast (show L ≤ n-1 by omega).trans (Nat.le_mul_of_pos_right _ h))
  have b := (div_lt_iff₀ he).mp a
  have sq : (Real.sqrt (n*N:ℕ))^2 = (Real.sqrt ((n-1)*N:ℕ))^2 + N := by
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast (show n*N = (n-1)*N+N by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega)])
  have interval : Real.sqrt (n*N:ℕ) < z + ε := by
    nlinarith [Real.sqrt_nonneg (↑((n-1)*N):ℝ)]
  have same : wave z = wave θ := by
    unfold wave z
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,
      show (↑((j:ℝ)*(2*Real.pi)) : ℂ)*Complex.I = ((j:ℤ):ℂ)*(2*Real.pi*Complex.I)
        by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  refine ⟨n,by omega,?_⟩
  rw [← same]
  exact (envelope _ _).trans_lt (by rw [abs_of_nonneg (sub_nonneg.mpr lo)];linarith)
#print axioms visits

theorem no_profile {N : ℕ} (h : 0 < N) (a : ℂ) :
    ¬Tendsto (fun n : ℕ => wave (Real.sqrt (n*N:ℕ))) atTop (𝓝 a) := by
  intro lim
  have unique (θ : ℝ) : wave θ = a := by
    by_contra ne
    have p : 0 < ‖wave θ-a‖ := norm_sub_pos_iff.mpr ne
    obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp lim _ (half_pos p)
    obtain ⟨n,hn,b⟩ := visits h θ _ (half_pos p) K
    have e := hK n hn
    rw [dist_eq_norm] at e
    rw [norm_sub_rev] at b
    linarith [norm_sub_le_norm_sub_add_norm_sub (wave θ) (wave (Real.sqrt (n*N:ℕ))) a]
  have q := (unique 0).trans (unique Real.pi).symm
  simp [wave,Complex.exp_pi_mul_I] at q
  norm_num at q
#print axioms no_profile

/-- A real b bounds the upper limit precisely when every larger
number eventually bounds all the entries. -/
def upper (x : ℕ → ℝ) (b : ℝ) := ∀ a > b, ∀ᶠ n in atTop, x n ≤ a

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem transient (A : X →L[ℂ] X) (B : W →L[ℂ] X)
    (x : ℕ → X) (r : ℕ → W) (dyn : ∀ i, x (i+1) = A (x i) + B (r i))
    {M ρ η : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ ρ) (lt : ρ < 1) (_he : 0 ≤ η)
    (powers : ∀ j : ℕ, ∀ z, ‖(A^j) z‖ ≤ M*ρ^j*‖z‖)
    (n : ℕ) (hr : ∀ i ≥ n, ‖r i‖ ≤ η) (k : ℕ) :
    ‖x (n+k) - (A^k) (x n)‖ ≤ M*‖B‖*η/(1-ρ)*(1-ρ^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := ih (n+1) (fun i hi => hr i (by omega))
    have e : x (n+(k+1)) - (A^(k+1)) (x n) =
        (x (n+1+k)-(A^k) (x (n+1))) + (A^k) (B (r n)) := by
      rw [dyn n,pow_succ,ContinuousLinearMap.mul_apply,map_add,show n+(k+1)=n+1+k by omega]
      abel
    rw [e]
    apply (norm_add_le _ _).trans
    have q := (powers k (B (r n))).trans
      (mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hr n le_rfl) (norm_nonneg B))) (by positivity))
    refine (add_le_add h q).trans (le_of_eq ?_)
    have hd : 1-ρ ≠ 0 := by linarith
    rw [pow_succ];field_simp;ring
#print axioms transient

/-- State deviation from the nominal periodic solution. A finite
initial segment is absorbed into the starting state at the tail cut. -/
theorem tail (A : X →L[ℂ] X) (B : W →L[ℂ] X)
    (x : ℕ → X) (r : ℕ → W) (dyn : ∀ i, x (i+1) = A (x i) + B (r i))
    {M ρ η : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ ρ) (lt : ρ < 1) (he : 0 ≤ η)
    (powers : ∀ j : ℕ, ∀ z, ‖(A^j) z‖ ≤ M*ρ^j*‖z‖)
    (hr : upper (fun i => ‖r i‖) η) :
    upper (fun n => ‖x n‖) (M*‖B‖*η/(1-ρ)) := by
  intro a ha
  have p : 0 < 1-ρ := by linarith
  have c : Continuous (fun t : ℝ => M*‖B‖*t/(1-ρ)) := by fun_prop
  obtain ⟨b,hb,e⟩ := ((show ∀ᶠ u in 𝓝[>] η, η < u from self_mem_nhdsWithin).and
    ((c.continuousWithinAt (x:=η) (s:=Set.Ioi η)).tendsto.eventually_lt_const ha)).exists
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hr b hb)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp lt).const_mul M).mul_const ‖x n‖
  rw [mul_zero,zero_mul] at lim
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually_lt_const (sub_pos.mpr e))
  filter_upwards [eventually_ge_atTop (n+k)] with j hj
  let d := j-n
  have eq : n+d=j := Nat.add_sub_of_le (by omega)
  have bp : 0 ≤ b := he.trans (le_of_lt hb)
  have a₁ := transient A B x r dyn hm hp lt bp powers n hn d
  have a₂ := powers d (x n)
  have a₃ := hk d (by unfold d;omega)
  have a₄ : 0 ≤ M*‖B‖*b/(1-ρ)*ρ^d := by positivity
  rw [← eq]
  linarith [norm_le_norm_sub_add (x (n+d)) ((A^d) (x n))]
#print axioms tail

/-- The block gain is the already certified √N / α operator norm
bound in the supremum norm of the data rows. -/
theorem persistent {N : ℕ} (hn : 0 < N)
    (A : X →L[ℂ] X) (B : W →L[ℂ] X) (C : X →L[ℂ] Y)
    (x : ℕ → X) (r : ℕ → W) (v : ℕ → Y) (dyn : ∀ i, x (i+1) = A (x i) + B (r i))
    {M ρ η σ α : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ ρ) (lt : ρ < 1) (he : 0 ≤ η)
    (hs : 0 ≤ σ) (ha : 0 < α)
    (powers : ∀ j : ℕ, ∀ z, ‖(A^j) z‖ ≤ M*ρ^j*‖z‖)
    (hr : upper (fun i => ‖r i‖) η) (hv : upper (fun i => ‖v i‖) σ)
    (E : ℕ → ℝ) (decoder : ∀ n, E n ≤ Real.sqrt N/α *
      ‖fun j : Fin N => C (x (n*N+j.val)) + v (n*N+j.val)‖) :
    upper E (Real.sqrt N/α * (σ+‖C‖*M*‖B‖/(1-ρ)*η)) := by
  let b := M*‖B‖*η/(1-ρ)
  have hb : 0 ≤ b := by
    have : 0 < 1-ρ := by linarith
    unfold b
    positivity
  intro a ha'
  let φ := fun t : ℝ => Real.sqrt N/α * (‖C‖*(b+t)+(σ+t))
  have c : Continuous φ := by unfold φ;fun_prop
  have e : φ 0 < a := by
    apply lt_of_eq_of_lt _ ha'
    unfold φ b
    ring
  obtain ⟨δ,hδ,z⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    ((c.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto.eventually_lt_const e)).exists
  change 0 < δ at hδ
  have state := tail A B x r dyn hm hp lt he powers hr
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((state (b+δ) (lt_add_of_pos_right b hδ)).and
    (hv (σ+δ) (by linarith)))
  filter_upwards [eventually_ge_atTop K] with n en
  refine (decoder n).trans (le_trans ?_ z.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ ‖C‖*(b+δ)+(σ+δ) by positivity)).mpr ?_
  intro j
  obtain ⟨h₁,h₂⟩ := hK (n*N+j.val) (by have := Nat.le_mul_of_pos_right n hn;omega)
  exact (norm_add_le _ _).trans (add_le_add ((C.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) h₂)
#print axioms persistent

theorem ambiguity {η : ℝ} (he : 0 < η) :
    ∃ p q : ℝ, p ≠ q ∧ |p| ≤ η ∧ |q| ≤ η ∧ ∀ _ : ℕ, p+(-p) = q+(-q) :=
  ⟨0,η,he.ne,by simpa using he.le,(abs_of_pos he).le,fun _ => by simp⟩
#print axioms ambiguity

end
end Sampling.Nominal
