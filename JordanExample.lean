import Figures
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Matrix
namespace Sampling.JordanExample
noncomputable section

abbrev Ix := Fin 3 × Fin 3
def t (i : Ix) := (i.1.val:ℝ)+i.2.val*Real.sqrt 2
def b (w : ℂ) (s : ℝ) := Complex.exp ((s:ℂ)*w)
def p := 2*(Real.pi:ℂ)*Complex.I
def q (s : ℝ) := b p s
def signal (z : ℂ) (s : ℝ) := (1+2/5*(s:ℂ))*b z s + 7/10*b (z+p) s
def hankel (z : ℂ) : Matrix Ix Ix ℂ := Matrix.of fun i j => signal z (t i+t j)

theorem split (z : ℂ) (s : ℝ) : b (z+p) s = b z s*q s := by
  simp [b,q,mul_add,Complex.exp_add]
#print axioms split

theorem fold (z : ℂ) (n : ℕ) : signal z n = (17/10+2/5*(n:ℂ))*b z n := by
  have h : q n = 1 := by
    unfold q b p
    simp
  rw [signal,split,h,Complex.ofReal_natCast]
  ring
#print axioms fold

theorem distinct :
    q (Real.sqrt 2) ≠ 1 ∧ q (Real.sqrt 2)^2 ≠ 1 ∧ q 1 = 1 := by
  have e (s : ℝ) (h : Irrational s) : q s ≠ 1 := by
    intro a
    obtain ⟨n,hn⟩ := (Grid.zeros s).mp (sub_eq_zero.mpr a.symm)
    exact h.ne_int n hn
  refine ⟨e _ irrational_sqrt_two,?_,?_⟩
  · have eq : q (Real.sqrt 2)^2 = q (2*Real.sqrt 2) := by
      unfold q b
      rw [pow_two,← Complex.exp_add]
      congr 1; push_cast;ring
    rw [eq]
    exact e _ (by simpa using irrational_sqrt_two.natCast_mul (show (2:ℕ)≠0 by decide))
  · unfold q b p
    simp
#print axioms distinct

def L (z : ℂ) : Matrix Ix (Fin 3) ℂ :=
  Matrix.of fun i => ![b z (t i), (t i:ℂ)*b z (t i), b (z+p) (t i)]
def R (z : ℂ) : Matrix (Fin 3) Ix ℂ :=
  Matrix.of fun k i => ![(1+2/5*(t i:ℂ))*b z (t i), 2/5*b z (t i), 7/10*b (z+p) (t i)] k
def pick : Fin 3 → Ix := ![(0,0),(1,0),(0,1)]

theorem factor (z : ℂ) : hankel z = L z * R z := by
  ext i j
  simp [hankel,signal,L,R,mul_apply,Fin.sum_univ_three,b,add_mul,Complex.exp_add]
  ring
#print axioms factor

theorem rank_three (z : ℂ) : (hankel z).rank = 3 := by
  have t0 : t (pick 0) = 0 := by norm_num [t,pick]
  have t1 : t (pick 1) = 1 := by norm_num [t,pick]
  have t2 : t (pick 2) = Real.sqrt 2 := by change (↑(0:ℕ):ℝ)+↑(1:ℕ)*Real.sqrt 2 = _;norm_num
  have b0 (w) : b w 0 = 1 := by simp [b]
  have q0 : q 0 = 1 := b0 _
  let c := b z 1 * b z (Real.sqrt 2) * (q (Real.sqrt 2)-1)
  have nz : c ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (sub_ne_zero.mpr distinct.1)
  have l : ((L z).submatrix pick id).det = c := by
    rw [Matrix.det_fin_three]
    simp [L,t0,t1,t2,b0,q0,split,distinct.2.2,c]
    ring
  have r : ((R z).submatrix id pick).det = -(2/5)^2*(7/10)*c := by
    rw [Matrix.det_fin_three]
    simp [R,t0,t1,t2,b0,q0,split,distinct.2.2,c]
    ring
  have inv : IsUnit ((hankel z).submatrix pick pick) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,factor,
      Matrix.submatrix_mul _ _ pick id pick Function.bijective_id,det_mul,l,r]
    exact mul_ne_zero nz (mul_ne_zero (by norm_num) nz)
  have full := Matrix.rank_of_isUnit _ inv
  rw [Fintype.card_fin] at full
  have h := Matrix.rank_submatrix_le pick (Equiv.refl Ix) (hankel z)
  have m := Matrix.rank_submatrix_le pick (Equiv.refl (Fin 3))
    ((hankel z).submatrix pick (Equiv.refl Ix)).transpose
  rw [Matrix.rank_transpose] at m
  have a : ((hankel z).submatrix pick pick).transpose.rank ≤ (hankel z).rank := m.trans h
  rw [Matrix.rank_transpose,full] at a
  refine le_antisymm ?_ a
  rw [factor]
  simpa using (Matrix.rank_mul_le_left (L z) (R z)).trans (Matrix.rank_le_card_width (L z))
#print axioms rank_three

abbrev State := ℂ × ℂ × ℂ
def shift (z : ℂ) (s : ℝ) (v : State) : State :=
  (b z s * (v.1+s*v.2.1),b z s*v.2.1,b (z+p) s*v.2.2)
def coeff (z : ℂ) (s : ℝ) : State :=
  ((1+2/5*(s:ℂ))*b z s,2/5*b z s,7/10*b (z+p) s)
def gen (z : ℂ) (v : State) : State :=
  (z*v.1+v.2.1,z*v.2.1,(z+p)*v.2.2)
def obs (v : State) := v.1+v.2.2

theorem coordinate (z : ℂ) (s a : ℝ) :
    coeff z (s+a) = shift z a (coeff z s) ∧ obs (coeff z s) = signal z s ∧
    obs (gen z (coeff z s)) = (2/5+z*(1+2/5*(s:ℂ)))*b z s + 7/10*(z+p)*b (z+p) s := by
  simp [coeff,obs,gen,signal,shift,b,add_mul,Complex.exp_add,Prod.ext_iff]
  ring_nf
  simp
#print axioms coordinate

def F (a c d : ℂ) (v : State) : State := (a*v.1+c*v.2.1,a*v.2.1,d*v.2.2)

theorem null (a c d : ℂ) (hc : c ≠ 0) (m : ℕ) (v : State) :
    (F a c d)^[m+1] v = 0 ↔
      (if a = 0 then (m = 0 → v.2.1 = 0) else (v.1 = 0 ∧ v.2.1 = 0)) ∧
      (d ≠ 0 → v.2.2 = 0) := by
  induction m generalizing v with
  | zero =>
    by_cases h : a = 0
    · simp [F,h,Prod.ext_iff,mul_eq_zero,hc];tauto
    simp [F,h,Prod.ext_iff,mul_eq_zero]
    constructor
    · rintro ⟨x,y,w⟩
      rw [y,mul_zero,add_zero] at x
      exact ⟨⟨(mul_eq_zero.mp x).resolve_left h,y⟩,fun e => w.resolve_left e⟩
    · rintro ⟨⟨x,y⟩,w⟩
      rw [x,y]
      by_cases r : d = 0 <;> simp_all
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih]
    by_cases h : a = 0
    · simp [F,h,mul_eq_zero];tauto
    simp [F,h,mul_eq_zero]
    constructor
    · rintro ⟨⟨x,y⟩,w⟩
      rw [y,mul_zero,add_zero] at x
      exact ⟨⟨(mul_eq_zero.mp x).resolve_left h,y⟩,fun e => (w e).resolve_left e⟩
    · rintro ⟨⟨x,y⟩,w⟩
      simp [x,y]
      exact fun nd => Or.inr (w nd)
#print axioms null

def residual (z u : ℂ) (s : ℝ) (v : State) := shift z s v - b u s • v

theorem test (z u : ℂ) (s : ℝ) (hs : s ≠ 0) (m : ℕ) (v : State) :
    (residual z u s)^[m+1] v = 0 ↔
    (if b z s = b u s then (m=0 → v.2.1 = 0) else (v.1 = 0 ∧ v.2.1 = 0)) ∧
    (b (z+p) s ≠ b u s → v.2.2 = 0) := by
  have e : residual z u s = F (b z s-b u s) (b z s*s) (b (z+p) s-b u s) := by
    funext v
    simp [residual,shift,F,Prod.ext_iff]
    ring_nf
    simp
  rw [e,null _ (b z s*s) _ (mul_ne_zero (show b z s ≠ 0 from Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hs))]
  simp only [ne_eq,sub_eq_zero]
#print axioms test

def joint (z u : ℂ) (n : ℕ) (v : State) :=
  (residual z u 1)^[n] v = 0 ∧ (residual z u (Real.sqrt 2))^[n] v = 0

/-- The joint kernels are given by their free coordinates. For all
positive powers these give (1,2,2), (1,1,1), (0,0,0) at orders 1..3. -/
theorem kernels (z : ℂ) (m : ℕ) (v : State) :
    (joint z z (m+1) v ↔ (m=0 → v.2.1=0) ∧ v.2.2=0) ∧
    (joint z (z+p) (m+1) v ↔ v.1=0 ∧ v.2.1=0) ∧
    (joint z (z-p) (m+1) v ↔ v=0) := by
  let r := Real.sqrt 2
  have pos : r ≠ 0 := by unfold r;positivity
  have same : b (z+p) 1 = b z 1 := by rw [split,distinct.2.2,mul_one]
  have h : b z r ≠ b (z+p) r := by
    rw [split]
    exact fun e => distinct.1 (mul_left_cancel₀ (show b z r ≠ 0 from Complex.exp_ne_zero _) (by simpa only [mul_one] using e.symm))
  have g : b (z-p) r * q r = b z r := by rw [← split,sub_add_cancel]
  have hn : b z r ≠ b (z-p) r := by
    intro e
    rw [← e] at g
    exact distinct.1 (mul_left_cancel₀ (show b z r ≠ 0 from Complex.exp_ne_zero _) (by simpa only [mul_one] using g))
  have hn' : b (z+p) r ≠ b (z-p) r := by
    intro e
    rw [← e,split,mul_assoc,← pow_two] at g
    exact distinct.2.1 (mul_left_cancel₀ (show b z r ≠ 0 from Complex.exp_ne_zero _) (by simpa only [mul_one] using g))
  simp only [joint,test _ _ 1 one_ne_zero,test _ _ (Real.sqrt 2) pos]
  dsimp only [r] at h hn hn'
  simp [same,h,h.symm,hn,hn',Prod.ext_iff]
  grind
#print axioms kernels

/-- The exact finite logarithm in these primary coordinates. The first
clock has a nilpotent of index two on the first summand. -/
theorem finite_log (z : ℂ) (v : State) :
    let A := fun u : State => (b z 1)⁻¹ • shift z 1 u - u
    A (A v) = 0 ∧ gen z v = z • v + A v - (2:ℂ)⁻¹ • A (A v) + (0,0,p*v.2.2) := by
  intro A
  have e (u : State) : A u = (u.2.1,0,0) := by
    have nz : b z 1 ≠ 0 := Complex.exp_ne_zero _
    have same : b (z+p) 1 = b z 1 := by rw [split,distinct.2.2,mul_one]
    simp [A,shift,same,Prod.ext_iff,inv_mul_cancel_left₀ nz]
  rw [e,e]
  simp [gen,Prod.ext_iff,add_mul]
#print axioms finite_log

end
end Sampling.JordanExample
