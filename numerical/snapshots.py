"""Capture scalar data after the existing assertions. Generate exact rational goals.
Run in the numerical folder with the distributed examples.py and NumPy.
The Python reductions and solver steps belong to the numerical experiment.
Only the comparisons on the fixed extracted data are Lean statements.
"""
from pathlib import Path
from fractions import Fraction
import numpy as np, json, sys
from collections import defaultdict
root=Path(__file__).resolve().parent
hooks={
 16:("constant_input","abs(T[1]@states[1]), max(abs(recovered-p))","$0 < 1/10^12 ∧ $1 < 1/10^8"),
 24:("singular_floor","svals[-1]","$0 > 1/1000"),
 33:("burst_sums","max(abs(first.cumsum()-(second+a).cumsum()))","$0 = 0"),
 57:("shifted_spectra","s[2],s[3],np.linalg.norm(U@V-V@U),max(abs(np.linalg.eigvals(U)-np.exp(l0*h))),*sorted(abs(ev-np.exp(l0*k))),*sorted(abs(ev-np.exp(l1*k)))",
     "$0 > 1/1000 ∧ $1 < 1/10^10 ∧ $2 < 1/10^10 ∧ $3 < 1/10^5 ∧ $4 < 1/10^5 ∧ $5 < 1/10^5 ∧ $6 ≥ 1/10^5 ∧ $7 < 1/10^5 ∧ $8 ≥ 1/10^5 ∧ $9 ≥ 1/10^5"),
 88:("kernel_dimensions","*seq0,*seq1,*absent,defect","$0 = 1 ∧ $1 = 2 ∧ $2 = 2 ∧ $3 = 1 ∧ $4 = 1 ∧ $5 = 1 ∧ $6 = 0 ∧ $7 = 0 ∧ $8 = 0 ∧ $9 < 1/10^10"),
 97:("cyclic_grid","count,occ.min(),occ.max()","$1 = max 0 (($0-32)/64) ∧ $2 = min 32 $0 / 64"),
 108:("radius","max(abs(b+u)),np.ptp(b),np.count_nonzero(u),r,L,max(abs(u-(-u))),2*(D+2*e)",
      "$0 ≤ 1/20+1/10^14 ∧ $1 ≤ 3/5+1/10^14 ∧ $2 = $3 ∧ 2*$3 < $4 ∧ $5 = $6"),
 166:("moment_max","delta","$0 < 1/10^6"),
 175:("fitted_parameters","max(abs(phases-np.repeat(tau,2))),*abs(amps-a.ravel()),*abs(a.ravel())","$0 < 1/10^5 ∧ $1 ≤ 1/10^7 + $5/10^5 ∧ $2 ≤ 1/10^7 + $6/10^5 ∧ $3 ≤ 1/10^7 + $7/10^5 ∧ $4 ≤ 1/10^7 + $8/10^5"),
 188:("target","best,np.sqrt(5.)","|$0-$1| < 1/10^11"),
 199:("interchange","np.max(abs(T(1.)-S@T(1.)@S)),np.linalg.matrix_rank(np.column_stack([x,T(1.)@x])),np.linalg.matrix_rank(np.vstack([C,C@T(1.)])),max(np.max(abs(C@T(t)@x-C@S@T(t)@S@x)) for t in np.linspace(0,3,61))",
      "$0 > 1/1000 ∧ $1 = 2 ∧ $2 = 2 ∧ $3 < 1/10^8"),
 207:("energies","*np.diag(projection).real","|$0-1| < 1/10^8 ∧ |$1-1| < 1/10^8 ∧ |$2| < 1/10^8"),
 216:("triangles","max(abs(primitive)),sigma,K*h,np.sqrt(2*K*sigma)","|$0-$1| < 1/10^8 ∧ |$2-$3| < 1/10^8"),
 228:("block_input","max(abs(np.linalg.solve(Z,x)-p))","$0 < 1/10^8"),
 239:("chords","actual,radius,abs(z[0]-z[1])","$0 ≤ $1 ∧ $1 < $2/2"),
 251:("observer_steps","n,abs(fit-real)","$1 ≤ (5/2)*(1/2)^%n + 1/10^8"),
 295:("posterior","max(abs(p-measured(1,72)),abs(s-measured(2,72))),dk,abs(p),eps,radius,estimate,onset,abs(p/phase-g@spike),abs(g@spike)",
      "$0 < $1 ∧ $2 > $3 ∧ $4 < $5 ∧ $5 ≤ 1-$4 ∧ |$5-$6| ≤ $4 ∧ $7 ≤ 5*$3 ∧ $2-$3 ≤ $8"),
 312:("counts","r,count(r,2*r),count(q//2,2*q)","$1 = $0+1 ∧ $2 = 0"),
 330:("periodic","t[-1]-t[0],h,np.max(np.abs(np.diff(x)-hstep*(u[:-1]+u[1:])/2)),max(abs(x)),K,max(abs(u[800:]-u[:-800])),max(abs(x[800:]-x[:-800])),u[len(t)//2]",
      "$0 = 5*(4*$1) ∧ $2 < 1/10^12 ∧ $3 ≤ $4*$1^2/2+1/10^12 ∧ $5 < 1/10^8 ∧ $6 < 1/10^8 ∧ |$7-$4*$1| < 1/10^8"),
 346:("windows","np.max(abs(m.T@m-np.maximum(0,width-np.abs(j[:,None]-j)))),floor,actual","$0 = 0 ∧ 0 < $1 ∧ $1 ≤ $2"),
 358:("heat","abs(np.exp(-tstar)-9*np.exp(-9*tstar)),midpoint(tstar),np.max(midpoint(t)),midpoint(0),det,abs(det-np.exp(-9*a-b)*(-np.expm1(-8*(b-a))))",
      "$0 < 1/10^13 ∧ $1 ≥ $2 ∧ $3 = 0 ∧ 0 < $4 ∧ $5 < 1/10^12"),
 374:("profile","np.max(abs(p-.75*np.cos(t)-.4*np.sin(np.sqrt(2)*t))),np.max(abs(u-p-d)),abs(y[-1]-p[-1]),abs(lower-1/np.sqrt(10))",
      "$0 < 1/10^8 ∧ $1 < 1/10^12 ∧ $2 < 4/1000 ∧ $3 < 1/10^13"),
 385:("mixed_grid","np.max(abs(measured-predicted)),np.max(measured[(j*k)==0]),np.min(measured[(j*k)!=0])",
      "$0 < 1/10^12 ∧ $1 < 1/10^12 ∧ $2 > 1/2")}
assert len(hooks)==23
def collect():
    data=defaultdict(list)
    def log(i,*xs):
        data[str(i)].append([str(Fraction(int(x)) if isinstance(x,(int,np.integer)) else Fraction(float(x))) for x in xs])
    lines=(root/'examples.py').read_text(encoding='utf-8-sig').splitlines()
    out=[]
    for i,line in enumerate(lines,1):
        out.append(line)
        if i in hooks:
            out.append(" "*(len(line)-len(line.lstrip()))+"log("+str(i)+","+hooks[i][1]+")")
    exec(compile("\n".join(out),'examples.py','exec'),{'log':log,'__name__':'__main__'})
    return data
def source(data):
    import re
    out=["import Progress","","/- Fixed scalar outputs for the 23 numerical illustrations.",
         "   Each theorem uses the exact ratio of the captured binary value, or an integer.",
         "   Script lines and column order refer to numerical/snapshots.py. -/",
         "namespace Sampling.Snapshots","set_option maxRecDepth 5000","set_option maxHeartbeats 3600000",""]
    for i,(name,expr,stmt) in hooks.items():
        checks=[]
        for row in data[str(i)]:
            prop=re.sub(r'\$(\d+)',lambda m:'('+row[int(m[1])]+' : ℚ)',stmt.replace('%n',row[0]))
            checks.append('('+prop+')')
        out+=['-- examples.py line '+str(i), 'theorem '+name+' :','    '+' ∧\n    '.join(checks)+' := by','  decide +kernel','#print axioms '+name,'']
    return '\n'.join(out+['end Sampling.Snapshots',''])
if __name__=='__main__':
    if '--recorded' in sys.argv:
        d=json.loads((root/'scalar-data.json').read_text())
    else:
        d=collect()
        (root/'scalar-data.json').write_text(json.dumps(d,indent=1))
    assert len(d)==23 and all(d.values())
    (root/'Snapshots.lean').write_text(source(d),encoding='utf8')
