import json
from pathlib import Path
p=Path(__file__).resolve().parent
D=json.loads((p/'capture.json').read_text())
def vals(k):
 return ['('+str(n)+' / '+str(d)+' : ℚ)' for n,d in D[k]]
def pairs(k):
 arr=vals(k)
 n=len(arr)//2
 return '[\n    '+',\n    '.join('('+a+', '+b+')' for a,b in zip(arr[:n],arr[n:]))+']'
def declaration(k, names):
 return '\n'.join('def '+name+' := '+x for name,x in zip(names.split(), vals(k)))
src=f"""import Progress

/- Exact binary output of the archived run in numerical/capture.json.
   Matrix entries are interleaved real and imaginary parts in row-major order.
   The right-hand column is an independent derivative prediction.
   No inference from output precision to algorithmic accuracy is used. -/
namespace Sampling.Recorded
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

def squareError (v : List (ℚ × ℚ)) : ℚ :=
  (v.map fun p => (p.1 - p.2)^2).sum

def matrices : List (ℚ × ℚ) := {pairs('generators')}

theorem frobenius :
    matrices.length = 18 ∧ Real.sqrt (squareError matrices : ℝ) < 1 / 10^10 := by
  have h : squareError matrices < 1 / 10^20 := by decide +kernel
  refine ⟨by decide, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
  have hh : (squareError matrices : ℝ) < ((1 / 10^20 : ℚ) : ℝ) := Rat.cast_lt.mpr h
  convert hh using 1
  norm_num
#print axioms frobenius

def moments : List (ℚ × ℚ) := {pairs('moments')}

theorem moment_errors : moments.length = 16 ∧
    ∀ i : Fin 8, (moments[2*i.val]!.1 - moments[2*i.val]!.2)^2 +
      (moments[2*i.val+1]!.1 - moments[2*i.val+1]!.2)^2 < 1 / 10^12 := by
  decide +kernel
#print axioms moment_errors

{declaration('squared','hi lo')}
{declaration('block','estimate least')}
{declaration('onsets','first second')}
{declaration('observer','state fitted truth')}
{declaration('posterior','onset target radius amplitude bound')}

def rounds (x : ℚ) (n scale : ℕ) : Prop := |x * scale - n| < 1 / 2
instance (x : ℚ) (n scale : ℕ) : Decidable (rounds x n scale) := by unfold rounds; infer_instance

theorem singular_values : rounds hi 102054 100000 ∧ rounds lo 411 100000 := by decide +kernel
#print axioms singular_values

theorem block_values : rounds estimate 75659 100000 ∧ rounds least 78629 100000 ∧
    0 < estimate ∧ estimate < least := by decide +kernel
#print axioms block_values

theorem fitted_times : rounds first 175 1000 ∧ rounds second 610 1000 := by decide +kernel
#print axioms fitted_times

theorem measured : rounds onset 815196 1000000 ∧ rounds target 815 1000 ∧
    rounds radius 836 100000 ∧ |onset - target| < radius ∧
    rounds amplitude 455 100000 ∧ amplitude ≤ bound ∧ bound < 5082 / 100000 := by
  decide +kernel
#print axioms measured

theorem observer : state > 25000000 ∧ |fitted - truth| < 12 / 10^8 := by decide +kernel
#print axioms observer

end Sampling.Recorded
"""
if (p.parent/'Recorded.lean').read_text(encoding="utf-8-sig").strip()!=src.strip():
 raise ValueError("Recorded.lean does not match capture.json")
from snapshots import source
if (p.parent/'Snapshots.lean').read_text(encoding='utf-8-sig').strip()!=source(json.loads((p/'scalar-data.json').read_text())).strip():
 raise ValueError('Snapshots.lean does not match scalar-data.json')
print('Regenerated both Lean files from the recorded rational data. Exact match.')
