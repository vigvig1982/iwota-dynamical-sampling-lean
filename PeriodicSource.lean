import Progress

open Set Metric MeasureTheory
namespace Sampling.PeriodicSource
noncomputable section

def lattice (h : ℝ) := range fun n : ℤ => (n:ℝ)*(4*h)
def tent (h t : ℝ) := h - infDist t (lattice h)

theorem lip (h s t : ℝ) : |tent h s - tent h t| ≤ |s-t| := by
  have e := (lipschitz_infDist_pt (lattice h)).dist_le_mul t s
  rw [dist_comm t s, Real.dist_eq,Real.dist_eq] at e
  simpa [tent,sub_sub_sub_cancel_left] using e

theorem continuous (h : ℝ) : Continuous (tent h) :=
  continuous_const.sub (lipschitz_infDist_pt (lattice h)).continuous

theorem shift (h t : ℝ) : tent h (t+4*h) = tent h t := by
  have ne : (lattice h).Nonempty := ⟨_,Set.mem_range_self (0:ℤ)⟩
  unfold tent
  congr 1
  apply le_antisymm
  · rw [le_infDist ne]
    rintro _ ⟨n,rfl⟩
    exact (infDist_le_dist_of_mem (x:=t+4*h) (show ↑(n+1)*(4*h) ∈ lattice h from
      Set.mem_range_self (n+1))).trans (by
      rw [Real.dist_eq,Real.dist_eq,Int.cast_add,Int.cast_one]
      apply le_of_eq
      congr 1
      ring)
  rw [le_infDist ne]
  rintro _ ⟨n,rfl⟩
  exact (infDist_le_dist_of_mem (x:=t) (show ↑(n-1)*(4*h) ∈ lattice h from
    Set.mem_range_self (n-1))).trans (by
    rw [Real.dist_eq,Real.dist_eq,Int.cast_sub,Int.cast_one]
    apply le_of_eq
    congr 1
    ring)

theorem centre {h t : ℝ} (hh : 0 < h) (ht : |t| ≤ 2*h) : tent h t = h - |t| := by
  have hz : (0:ℝ) ∈ lattice h := ⟨0,by simp⟩
  unfold tent
  congr 1
  apply le_antisymm
  · simpa [Real.dist_eq] using infDist_le_dist_of_mem (x:=t) hz
  rw [le_infDist ⟨_,hz⟩]
  rintro _ ⟨n,rfl⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy n 0 with lt | rfl | gt
  · have k : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    apply le_trans _ (le_abs_self _)
    nlinarith [neg_le_abs t]
  · simp
  have k : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  apply le_trans _ (neg_le_abs _)
  nlinarith [le_abs_self t]

theorem reduce {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ∃ n : ℤ, |t - n * (2*p)| ≤ p := by
  let n := ⌊(t+p)/(2*p)⌋
  have a := (le_div_iff₀ (by positivity : 0 < 2*p)).mp (Int.floor_le ((t+p)/(2*p)))
  have b := (div_lt_iff₀ (by positivity : 0 < 2*p)).mp (Int.lt_floor_add_one ((t+p)/(2*p)))
  refine ⟨n,abs_le.mpr ?_⟩
  unfold n
  constructor <;> linarith

theorem anti {h : ℝ} (hh : 0 < h) : Function.Antiperiodic (tent h) (2*h) := by
  intro t
  have per : Function.Periodic (tent h) (4*h) := shift h
  obtain ⟨n,hn⟩ := reduce (show 0 < 2*h by positivity) t
  rw [show 2*(2*h) = 4*h by ring] at hn
  rw [← per.sub_int_mul_eq (x := t+2*h) n,← per.sub_int_mul_eq (x := t) n,
    add_sub_right_comm,centre hh hn]
  set s := t - ↑n * (4*h)
  rcases le_total s 0 with l | r
  · rw [centre hh (abs_le.mpr (by constructor <;> linarith [neg_le_abs s] : -(2*h) ≤ s+2*h ∧ s+2*h ≤ 2*h)),
      abs_of_nonneg (by linarith [neg_le_abs s] : 0 ≤ s+2*h),abs_of_nonpos l]
    ring
  rw [show s+2*h = s-2*h+4*h by ring,shift,
    centre hh (abs_le.mpr (by constructor <;> linarith [le_abs_self s] : -(2*h) ≤ s-2*h ∧ s-2*h ≤ 2*h)),
    abs_of_nonpos (by linarith [le_abs_self s] : s-2*h ≤ 0),abs_of_nonneg r]
  ring



def primitive (h t : ℝ) := ∫ s in (0:ℝ)..t, tent h s

theorem first {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hle : t ≤ 2*h) :
    primitive h t = t*h - t^2/2 := by
  have e : EqOn (tent h) (fun s => h-s) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro s hs
    rw [centre hh (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hle),abs_of_nonneg hs.1]
  unfold primitive
  rw [intervalIntegral.integral_congr e,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

theorem second {h : ℝ} (hh : 0 < h) : Function.Antiperiodic (primitive h) (2*h) := by
  intro t
  have eq := intervalIntegral.integral_add_adjacent_intervals
    ((continuous h).intervalIntegrable 0 (2*h) (μ := volume))
    ((continuous h).intervalIntegrable (2*h) (t+2*h))
  have ez : primitive h (2*h) = 0 := by
    rw [first hh (by positivity) le_rfl]
    ring
  have tr := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) (tent h) (2*h)
  simp only [zero_add,show ∀ x, tent h (x+2*h) = -tent h x from anti hh,
    intervalIntegral.integral_neg] at tr
  unfold primitive at *
  rw [← eq,ez,zero_add,← tr]

theorem band {h : ℝ} (hh : 0 < h) (t : ℝ) : |primitive h t| ≤ h^2/2 := by
  have per : Function.Periodic (fun x => |primitive h x|) (2*h) :=
    fun x => by dsimp only; rw [second hh x,abs_neg]
  let n := ⌊t/(2*h)⌋
  have a := (le_div_iff₀ (by positivity : 0 < 2*h)).mp (Int.floor_le (t/(2*h)))
  have b := (div_lt_iff₀ (by positivity : 0 < 2*h)).mp (Int.lt_floor_add_one (t/(2*h)))
  let s := t - ↑n*(2*h)
  have hs : 0 ≤ s := sub_nonneg.mpr a
  have hu : s ≤ 2*h := by unfold s n; linarith
  have e : |primitive h s| = |primitive h t| := per.sub_int_mul_eq n
  rw [← e,first hh hs hu,abs_of_nonneg (by nlinarith : 0 ≤ s*h-s^2/2)]
  nlinarith [sq_nonneg (s-h)]

def Fits (h K b : ℝ) (u y : ℝ → ℝ) : Prop :=
  Continuous u ∧ Function.Periodic u (4*h) ∧
    (∀ s t, |u s-u t| ≤ K*|s-t|) ∧
    ∀ s, |y s - (b + ∫ t in (0:ℝ)..s, u t)| ≤ K*h^2/2

theorem hidden {h K : ℝ} (hh : 0 < h) {a : ℝ} (ha : |a| = K) :
    Fits h K 0 (fun t => a*tent h t) 0 := by
  refine ⟨continuous_const.mul (continuous h),fun t => by dsimp only; rw [shift],?_,?_⟩
  · intro s t
    rw [← mul_sub,abs_mul,ha]
    exact mul_le_mul_of_nonneg_left (lip _ _ _) (ha ▸ abs_nonneg a)
  intro s
  rw [Pi.zero_apply,zero_add,zero_sub,abs_neg,intervalIntegral.integral_const_mul,abs_mul,ha,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (band hh s) (ha ▸ abs_nonneg a)



theorem reflected {h K b : ℝ} {u y : ℝ → ℝ} (H : Fits h K b u y) :
    HalfRecord h K (K*h^2/2) (-b) (u 0) (fun t => -y (-t)) := by
  obtain ⟨hc,_,lip',fit⟩ := H
  refine ⟨fun t => u (-t),hc.comp continuous_neg,by simp,?_,?_⟩
  · intro s _ t _
    simpa only [neg_sub_neg,abs_sub_comm t s] using lip' (-s) (-t)
  intro s _
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]
  convert fit (-s) using 1
  rw [← abs_neg (y (-s) - _)]
  congr 1
  ring

/-- At the critical noise level even a rule using the entire two-sided
record of a periodic source has the same minimax radius. -/
theorem periodic_minimax {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (R : ℝ) :
    (∃ F : (ℝ → ℝ) → ℝ, ∀ (y u : ℝ → ℝ) (b : ℝ), Fits h K b u y →
       |F y - u 0| ≤ R) ↔ K*h ≤ R := by
  constructor
  · rintro ⟨F,hF⟩
    have peak : tent h 0 = h := by
      rw [centre hh (by rw [abs_zero]; positivity), abs_zero,sub_zero]
    have p := hF 0 _ 0 (hidden hh (abs_of_nonneg hk))
    have m := hF 0 _ 0 (hidden hh (a := -K) (by rw [abs_neg,abs_of_nonneg hk]))
    simp only [peak,abs_le] at p m
    linarith
  intro bound
  obtain ⟨G,hG⟩ := (continuous_minimax hh hk R).mpr bound
  refine ⟨fun y => G y (fun t => -y (-t)),?_⟩
  intro y u b fit
  exact hG y _ b (u 0) ⟨u,fit.1,rfl,fun s _ t _ => fit.2.2.1 s t,
    fun s _ => fit.2.2.2 s⟩ (reflected fit)

#print axioms lip
#print axioms continuous
#print axioms shift
#print axioms centre
#print axioms reduce
#print axioms anti
#print axioms first
#print axioms second
#print axioms band
#print axioms hidden
#print axioms reflected
#print axioms periodic_minimax
end
end Sampling.PeriodicSource
