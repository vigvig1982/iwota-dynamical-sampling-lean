import Progress
import Mathlib.Topology.UniformSpace.Ascoli

open Filter Topology Set Metric
open Sampling.Zeros
namespace Sampling.Limits
noncomputable section
variable {J : Type*}

/-- For a triangular array, annihilation of all moments implies
annihilation against every fixed power of a quadratic peak. -/
theorem peak_moment (s : ℕ → Finset J) (c : ℕ → J → ℂ) (u : ℕ → J → ℝ)
    (a : ℝ)
    (mom : ∀ m : ℕ, Tendsto (fun n => ∑ i ∈ s n, c n i * (u n i : ℂ)^m) atTop (𝓝 0))
    (p m : ℕ) :
    Tendsto (fun n => ∑ i ∈ s n, c n i * ((↑(1-(u n i-a)^2 : ℝ)) : ℂ)^p *
      (u n i : ℂ)^m) atTop (𝓝 0) := by
  induction p generalizing m with
  | zero => simpa using mom m
  | succ p ih =>
    have h := (((ih m).mul_const (1-(a:ℂ)^2)).add
      ((ih (m+1)).mul_const (2*(a:ℂ)))).sub (ih (m+2))
    simp only [zero_mul,add_zero,sub_zero] at h
    apply h.congr'
    filter_upwards with n
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    ring


/-- A central atom of fixed weight isolated uniformly from all other
nodes cannot occur in an array whose moments all tend to zero. -/
theorem peak_contradiction (s : ℕ → Finset J) (j : ℕ → J)
    (c : ℕ → J → ℂ) (u : ℕ → J → ℝ)
    {a q C : ℝ} {w : ℂ} (hw : w ≠ 0) (hq : 0 ≤ q) (lt : q < 1)
    (central : ∀ n, j n ∈ s n ∧ u n (j n) = a ∧ c n (j n) = w)
    (gap : ∀ n i, i ∈ s n → i ≠ j n → |1-(u n i-a)^2| ≤ q)
    (mass : ∀ n, ∑ i ∈ s n, ‖c n i‖ ≤ C)
    (mom : ∀ m : ℕ, Tendsto (fun n => ∑ i ∈ s n, c n i * (u n i : ℂ)^m) atTop (𝓝 0)) :
    False := by
  classical
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq lt).const_mul C
  rw [mul_zero] at lim
  obtain ⟨p,hp⟩ := (lim.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr hw)))).exists
  let f (n : ℕ) (i : J) := c n i * (↑(1-(u n i-a)^2 : ℝ) : ℂ)^p
  have h : Tendsto (fun n => ∑ i ∈ s n, f n i) atTop (𝓝 0) := by
    simpa only [pow_zero,mul_one,f] using peak_moment s c u a mom p 0
  obtain ⟨n,hn⟩ := (h.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < ‖w‖/2 by rw [norm_zero]; exact half_pos (norm_pos_iff.mpr hw)))).exists
  let E := (s n).erase (j n)
  have bound : ‖∑ i ∈ E, f n i‖ ≤ C*q^p := by
    calc
      _ ≤ ∑ i ∈ E, ‖f n i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ E, ‖c n i‖ * q^p := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
        unfold f
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (gap n i mem ne) _) (norm_nonneg _)
      _ ≤ C*q^p := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => norm_nonneg _)).trans (mass n)
  obtain ⟨hj,hu,hc⟩ := central n
  have e : (∑ i ∈ E, f n i) + w = ∑ i ∈ s n, f n i := by
    have t := (s n).sum_erase_add (f n) hj
    rw [show f n (j n) = w by simp [f,hu,hc]] at t
    exact t
  have r := norm_sub_le (∑ i ∈ s n, f n i) (∑ i ∈ E, f n i)
  rw [show (∑ i ∈ s n, f n i) - (∑ i ∈ E, f n i) = w by rw [← e,add_sub_cancel_left]] at r
  change C*q^p < ‖w‖/2 at hp
  change ‖∑ i ∈ s n, f n i‖ < ‖w‖/2 at hn
  linarith


/-- Relative compactness on the open half-plane via the compact-open
topology. The pointwise closure lives in a product of compact disks. -/
theorem select_limit (f : ℕ → half → ℂ) (he : Equicontinuous f)
    (hb : ∀ x, ∃ M, ∀ n, ‖f n x‖ ≤ M) :
    ∃ (g : half → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  have ho : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
  letI : LocallyCompactSpace half := ho.locallyCompactSpace
  let A := closure (range f)
  have hc : Set.Equicontinuous A :=
    Set.Equicontinuous.closure (equicontinuous_iff_range.mp he)
  choose M b using hb
  have compact : IsCompact A := by
    have p := isCompact_univ_pi (fun x => isCompact_closedBall (0 : ℂ) (M x))
    apply p.of_isClosed_subset isClosed_closure
    apply closure_minimal _ p.isClosed
    rintro _ ⟨n,rfl⟩ x _
    simpa using b x n
  let S := {g : C(half,ℂ) | (⇑g) ∈ A}
  have img : ContinuousMap.toFun '' S = A := by
    ext g
    constructor
    · rintro ⟨u,h,rfl⟩
      exact h
    intro hg
    exact ⟨⟨g,hc.continuous ⟨g,hg⟩⟩,hg,rfl⟩
  have eqc : Equicontinuous ((↑) : S → half → ℂ) := by
    let index (u : S) : A := ⟨u.val,u.property⟩
    exact Equicontinuous.comp hc index
  have kp := ArzelaAscoli.isCompact_of_equicontinuous S (img.symm ▸ compact) eqc
  let u (n : ℕ) : C(half,ℂ) := ⟨f n,he.continuous n⟩
  obtain ⟨g,_,φ,hφ,lim⟩ := kp.tendsto_subseq (x := u)
    (fun n => show f n ∈ A from subset_closure (mem_range_self n))
  exact ⟨g,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp lim⟩

theorem normal_family (f : ℕ → ℂ → ℂ) (hd : ∀ n, DifferentiableOn ℂ (f n) half)
    (bound : ∀ d : ℝ, 0 < d → ∃ M, ∀ n (z : ℂ), d ≤ z.re → ‖f n z‖ ≤ M) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) F atTop half ∧
      DifferentiableOn ℂ F half := by
  let g (n : ℕ) (z : half) := f n z
  have bc (z : half) : ∃ M, ∀ n, ‖g n z‖ ≤ M := by
    obtain ⟨M,hM⟩ := bound z.val.re z.property
    exact ⟨M,fun n => hM n z.val le_rfl⟩
  have he : Equicontinuous g := by
    intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let r := z.val.re / 2
    have hr : 0 < r := half_pos z.property
    obtain ⟨M,hM⟩ := bound r hr
    have hz : r ≤ z.val.re := by unfold r; linarith [show 0 < z.val.re from z.property]
    have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 z.val hz)
    have local_re (y : ℂ) (hy : y ∈ ball z.val r) : r ≤ y.re := by
      rw [mem_ball,dist_eq_norm] at hy
      have h := (Complex.abs_re_le_norm (y-z.val)).trans_lt hy
      rw [Complex.sub_re] at h
      have k := (abs_lt.mp h).1
      unfold r at *
      linarith
    have hc : 0 < (2*M+1)/r := by positivity
    refine ⟨min r (ε / ((2*M+1)/r)), lt_min hr (div_pos hε hc), ?_⟩
    intro y h n
    obtain ⟨a,b⟩ := lt_min_iff.mp h
    have d : DifferentiableOn ℂ (f n) (ball z.val r) :=
      (hd n).mono (fun y hy => hr.trans_le (local_re y hy))
    have mp : MapsTo (f n) (ball z.val r) (closedBall (f n z.val) (2*M+1)) := by
      intro u hu
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hM n u (local_re u hu),hM n z.val hz])
    rw [dist_comm]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball d mp
      (show y.val ∈ ball z.val r from a)).trans_lt ((lt_div_iff₀' hc).mp b)
  obtain ⟨G,φ,hφ,hg⟩ := select_limit g he bc
  classical
  let F := fun z : ℂ => if h : z ∈ half then G ⟨z,h⟩ else 0
  have lim : TendstoLocallyUniformlyOn (fun n => f (φ n)) F atTop half := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : F ∘ ((↑) : half → ℂ) = G := by funext z; simp [F,z.property]
    rw [e]
    exact hg
  exact ⟨F,φ,hφ,lim,lim.differentiableOn (Eventually.of_forall fun n => hd (φ n))
    (isOpen_lt continuous_const Complex.continuous_re)⟩


def wave (s : Finset J) (a : J → ℂ) (r : J → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, a i * Complex.exp (-↑(r i) * z)

theorem regular (s : Finset J) (a : J → ℂ) (r : J → ℝ) :
    DifferentiableOn ℂ (wave s a r) half := by
  unfold wave
  fun_prop

theorem wave_bound (s : Finset J) (a : J → ℂ) (r : J → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) {d : ℝ} {z : ℂ} (hd : d ≤ z.re) :
    ‖wave s a r z‖ ≤ ∑ i ∈ s, ‖a i‖ * Real.exp (-r i * d) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_le_mul_of_nonpos_left hd (neg_nonpos_of_nonneg (hr i hi))

theorem node_gap {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t : ℝ, 0 ≤ t → (t ≤ a ∨ b ≤ t) →
      |1-(Real.exp (-t) - Real.exp (-1))^2| ≤ q := by
  let δ := min 1 (min (Real.exp (-a)-Real.exp (-1)) (Real.exp (-1)-Real.exp (-b)))
  have pos : 0 < δ := by
    unfold δ
    exact lt_min one_pos (lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))))
  have le : δ ≤ 1 := min_le_left _ _
  refine ⟨1-δ^2, by nlinarith, by nlinarith, fun t ht gap => ?_⟩
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have ho : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have lo : -1 ≤ Real.exp (-t) - Real.exp (-1) := by linarith [Real.exp_pos (-t)]
  have hi : Real.exp (-t) - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  rw [abs_of_nonneg (by nlinarith : 0 ≤ 1-(Real.exp (-t) - Real.exp (-1))^2)]
  have d := min_le_right (1:ℝ) (min (Real.exp (-a)-Real.exp (-1)) (Real.exp (-1)-Real.exp (-b)))
  change δ ≤ _ at d
  rcases gap with ta | bt
  · have u := d.trans (min_le_left _ _)
    have k := Real.exp_le_exp.mpr (neg_le_neg ta)
    nlinarith
  · have u := d.trans (min_le_right _ _)
    have k := Real.exp_le_exp.mpr (neg_le_neg bt)
    nlinarith

theorem wave_moment (s : Finset J) (a : J → ℂ) (r : J → ℝ) (m : ℕ) :
    (∑ i ∈ s, a i * (Real.exp (-r i):ℂ) * (Real.exp (-r i):ℂ)^m) =
    wave s a r ((m:ℂ)+1) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_nat_mul,
    mul_assoc,← Complex.exp_add]
  congr 2
  ring


/-- Conditions on finite, rescaled exponential sums only. No limiting
rates, analytic function or convergence hypothesis is required. -/
structure ArrayData (J : Type*) where
  s : ℕ → Finset J
  j : ℕ → J
  a : ℕ → J → ℂ
  r : ℕ → J → ℝ
  pos : ∀ n i, i ∈ s n → 0 ≤ r n i
  centre : ∀ n, j n ∈ s n ∧ r n (j n) = 1 ∧ a n (j n) = 1
  separated : ∃ u v : ℝ, u < 1 ∧ 1 < v ∧
    ∀ n i, i ∈ s n → i ≠ j n → r n i ≤ u ∨ v ≤ r n i
  weighted : ∀ d : ℝ, 0 < d → ∃ M : ℝ,
    ∀ n, ∑ i ∈ s n, ‖a n i‖ * Real.exp (-r n i * d) ≤ M

def signal (A : ArrayData J) (n : ℕ) := wave (A.s n) (A.a n) (A.r n)

theorem extract (A : ArrayData J) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => signal A (φ n)) F atTop half ∧
      DifferentiableOn ℂ F half ∧ ∃ z ∈ half, F z ≠ 0 := by
  have h (d : ℝ) (hd : 0 < d) :
      ∃ M, ∀ n (z : ℂ), d ≤ z.re → ‖signal A n z‖ ≤ M := by
    obtain ⟨M,b⟩ := A.weighted d hd
    exact ⟨M,fun n _ hz => (wave_bound _ (A.a n) _ (A.pos n) hz).trans (b n)⟩
  obtain ⟨F,φ,hφ,lim,dif⟩ := normal_family (signal A) (fun n => regular _ _ _) h
  refine ⟨F,φ,hφ,lim,dif,?_⟩
  by_contra! hz
  let u (n : ℕ) (i : J) := Real.exp (-A.r (φ n) i)
  let c (n : ℕ) (i : J) := A.a (φ n) i * (u n i : ℂ)
  obtain ⟨lo,hi,hl,hh,gap⟩ := A.separated
  obtain ⟨q,hq,lt,small⟩ := node_gap hl hh
  obtain ⟨C,bd⟩ := A.weighted 1 one_pos
  refine peak_contradiction (A.s ∘ φ) (A.j ∘ φ) c u (a := Real.exp (-1))
    (C := C) (w := ↑(Real.exp (-1))) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    hq lt ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨mem,r,a⟩ := A.centre (φ n)
    simp only [Function.comp_apply,c,u,r,a,one_mul,mem,and_self]
  · intro n i mem ne
    exact small _ (A.pos _ _ mem) (gap _ _ mem ne)
  · intro n
    simpa only [Function.comp_apply,c,u,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),mul_one] using bd (φ n)
  · intro m
    have hm : (m:ℂ)+1 ∈ half := by
      change 0 < ((m:ℂ)+1).re
      simp
      positivity
    have v := lim.tendsto_at hm
    rw [hz _ hm] at v
    exact v.congr' (Eventually.of_forall fun n => (wave_moment _ _ _ m).symm)


/-- Both alternatives now start with the finite sums. -/
theorem escaping (A : ArrayData J) {K : Set ℂ} (compact : IsCompact K) (inside : K ⊆ half)
    {S : ℕ → Finset ℂ} {w : ℕ → ℝ}
    (pos : ∀ n, 0 < w n) (sites : ∀ n, (S n : Set ℂ) ⊆ K)
    {η : ℝ} (he : 0 < η) (count : ∀ n, η ≤ w n * (S n).card)
    (localMass : ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ n in atTop, mass S w U n < ε) :
    ¬ Tendsto (fun n => ∑ t ∈ S n, w n * ‖signal A n t‖ ^ 2) atTop (𝓝 0) := by
  intro small
  obtain ⟨F,φ,hφ,lim,dif,z,hz,ne⟩ := extract A
  have sub : TendstoUniformlyOn (fun n => signal A (φ n)) F atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp (lim.mono inside)
  refine ne (escaping_centre (S := S ∘ φ) (w := w ∘ φ) compact inside
    (fun n => pos _) (fun n => sites _) he (fun n => count _) ?_
    dif _ sub (small.comp hφ.tendsto_atTop) z hz)
  intro y hy ε hε
  obtain ⟨U,op,mem,b⟩ := localMass y hy ε hε
  exact ⟨U,op,mem,hφ.tendsto_atTop.eventually b⟩

theorem stationary (A : ArrayData J) {a b η u C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < η) (hu : 0 < u)
    (Λ : Set ℝ)
    (count : ∀ T : ℝ, ∃ (R : ℝ) (S : Finset ℝ), T < R ∧ η*R ≤ (S.card:ℝ) ∧
       ∀ t ∈ S, t ∈ Λ ∧ a*R ≤ t ∧ t ≤ b*R)
    (bound : ∀ n, ∑ i ∈ A.s n, ‖A.a n i‖ ≤ C) :
    ¬ ∀ t ∈ Λ, 1 < t → Tendsto (fun n => signal A n ↑(u*t)) atTop (𝓝 0) := by
  intro small
  obtain ⟨F,φ,hφ,lim,dif,z,hz,ne⟩ := extract A
  have h : Sampling.Zeros.Bounded C F := by
    refine ⟨dif,fun y hy => ?_⟩
    refine le_of_tendsto ((lim.tendsto_at hy).norm) (Eventually.of_forall fun n => ?_)
    exact (wave_bound _ _ _ (A.pos (φ n)) (show 0 ≤ y.re from le_of_lt hy)).trans
      (by simpa using bound (φ n))
  refine ne (decay_scale_zeros h ha hb he hu Λ ?_ count z hz)
  intro t ht ht'
  have mem : (↑(u*t):ℂ) ∈ half := by
    change 0 < (↑(u*t):ℂ).re
    rw [Complex.ofReal_re]
    exact mul_pos hu (one_pos.trans ht')
  exact tendsto_nhds_unique (lim.tendsto_at mem) ((small t ht ht').comp hφ.tendsto_atTop)

#print axioms peak_moment
#print axioms peak_contradiction
#print axioms select_limit
#print axioms normal_family
#print axioms regular
#print axioms wave_bound
#print axioms node_gap
#print axioms wave_moment
#print axioms extract
#print axioms escaping
#print axioms stationary
end
end Sampling.Limits

