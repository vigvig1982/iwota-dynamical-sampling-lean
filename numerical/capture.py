"""Run the supplied examples unchanged except for read-only recording hooks."""
from pathlib import Path
import numpy as np, json
p=Path(__file__).parent
def capture(source):
    values={'numpy':np.__version__}
    def record(k,*args):
        values[k]=[float(x).as_integer_ratio() for x in args]
    def complex_parts(z):
        return [u for v in np.asarray(z).flat for u in [v.real,v.imag]]
    hooks={
     24:"record('squared',*(svals[[0,-1]]**2))",
     88:"record('generators',*complex_parts(Gobs),*complex_parts(identify(Hd)))",
     166:"record('moments',*complex_parts(c),*complex_parts(basis(zeta)@a.ravel()))",
     175:"record('onsets',*fitted)",
     253:"record('observer',abs(state[0]),fit,real)",
     295:"    record('posterior',estimate,onset,radius,abs(p/phase-g@spike),5*eps)",
     346:"    record('block',floor,actual)"}
    code='\n'.join(x+('\n'+hooks[i] if i in hooks else '') for i,x in enumerate(source.splitlines(),1))
    exec(compile(code,'examples.py','exec'),{'record':record,'complex_parts':complex_parts,'__name__':'__main__'})
    return values
if __name__=='__main__':
    import sys
    res=capture((p/'examples.py').read_text(encoding='utf-8-sig'))
    (p/('capture.json' if len(sys.argv)==1 else sys.argv[1])).write_text(json.dumps(res,indent=1))
