"""Finite consistency checks for the IWOTA survey. Requires Python and NumPy.
These computations illustrate the models. See Theorem-index.md for the separate formal proofs.
"""
import numpy as np

# The profile at the second time is outside the second frequency space.
A = np.array([[0., 0.], [1., 0.]])
B = np.array([1., 0.])
p = np.array([1., 1.])
states = np.array([[1., 1.], [1., 1.]])
z = np.array([1., -1.])
T = np.array([np.linalg.solve(s*np.eye(2) - A, B) for s in z])
recovered = np.fft.ifft([np.linalg.pinv(H[:, None])[0] @ v
                         for H, v in zip(T, np.fft.fft(states, axis=0))])
assert abs(T[1] @ states[1]) < 1e-12
assert np.allclose(recovered, p)
print('Section 4. Fourier first recovers the constant input', recovered.real)

# Finite sections of an annular sampling set with growing gaps.
times = np.concatenate([np.arange(4**j, 2*4**j+1) for j in range(7)])
rates = 4.**(-np.arange(7))
columns = np.exp(-times[:, None] * rates) * np.sqrt(rates)
svals = np.linalg.svd(columns, compute_uv=False)
assert svals[-1] > 0.001
print('Section 3. Squared singular values at the two ends of a finite example',
      np.round(svals[[0, -1]]**2, 7))

# A triangular background and two alternating, finite impulse trains.
n = np.arange(20)
a = np.minimum(n+0.5, 20-n-0.5)
first = np.where(n % 2 == 0, a, 0.)
second = np.where(n % 2 == 1, -a, 0.)
assert np.array_equal(first.cumsum(), (second+a).cumsum())
print('Section 5. Largest grid discrepancy for distinct trains',
      np.max(abs(first.cumsum()-(second+a).cumsum())))

# Two modes alias exactly under one clock. A third state supplies a Jordan term.
h, k = 1., np.sqrt(2.)
l0 = -0.07+0.35j
l1 = l0+2j*np.pi
def y(n, m):
    t = n*h+m*k
    return (1+0.4*t)*np.exp(l0*t)+0.7*np.exp(l1*t)
pairs = [(i,j) for i in range(3) for j in range(3)]
def moment(a=0,b=0):
    return np.array([[y(i+p+a,j+q+b) for i,j in pairs] for p,q in pairs])
H = moment()
u,s,vh = np.linalg.svd(H, full_matrices=False)
assert s[2] > 1.e-3 and s[3] < 1.e-10
def identify(H1):
    return u[:,:3].conj().T @ H1 @ vh.conj().T[:,:3] @ np.diag(1/s[:3])
U,V = identify(moment(1,0)),identify(moment(0,1))
assert np.linalg.norm(U @ V - V @ U) < 1.e-10
assert np.allclose(np.linalg.eigvals(U),np.exp(l0*h),atol=1e-5)
ev = np.linalg.eigvals(V)
assert np.count_nonzero(abs(ev-np.exp(l0*k))<1.e-5)==2
assert np.count_nonzero(abs(ev-np.exp(l1*k))<1.e-5)==1
print('Section 8. Hankel rank 3. The second clock separates the two aliased modes.')




# Test the joint kernels and the logarithm on the two shifts recovered
# from samples, in the singular-vector coordinates of the observed space.
def fit_primary(U,V,z):
    eye = np.eye(3)
    A, B = np.exp(-h*z)*U-eye, np.exp(-k*z)*V-eye
    def joint(m):
        stacked = np.vstack([np.linalg.matrix_power(M,m) for M in (A,B)])
        _,sigma,Q = np.linalg.svd(stacked,full_matrices=False)
        return Q.conj().T[:,sigma<1.e-8]
    dims = [joint(j).shape[1] for j in (1,2,3)]
    P = joint(3)
    # The dimension bound is 3, so the log series stops after two terms.
    GP = z*P+(A@P-0.5*A@A@P)/h
    return dims,P,GP
seq0,P0,GP0 = fit_primary(U,V,l0)
seq1,P1,GP1 = fit_primary(U,V,l1)
absent,_,_ = fit_primary(U,V,l0-2j*np.pi)
assert seq0==[1,2,2] and seq1==[1,1,1] and absent==[0,0,0]
Gobs = np.hstack([GP0,GP1])@np.linalg.inv(np.hstack([P0,P1]))
# H represents measured columns. The derivative of the exact signal
# supplies an independent prediction in the same quotient coordinates.
def dy(t):
    return (0.4+l0*(1+0.4*t))*np.exp(l0*t)+0.7*l1*np.exp(l1*t)
Hd = np.array([[dy((i+p)*h+(j+q)*k) for i,j in pairs] for p,q in pairs])
defect = np.linalg.norm(Gobs-identify(Hd))
assert defect<1.e-10
print('Section 8. Joint kernel dimensions',seq0,seq1,'and generator error',defect)

# The precise threshold of the translation example on a cyclic grid.
d = 64
mask = (np.arange(d) < d//2).astype(float)
for count in [16,32,33,48,64]:
    occ = sum(np.roll(mask,t) for t in range(count)) / d
    assert occ.min() == max(0,(count-d//2)/d)
    assert occ.max() == min(d//2,count)/d
print('Section 2. Discrete translation has critical count 32 of 64.')

# Compare the two sharp feasible scalar estimates.
D,e,r,L = 0.6,0.05,1,5
b = np.full(L,e)
b[2] += D
u = np.zeros(L)
u[2] = -(D+2*e)
assert np.max(abs(b+u)) <= e+1.e-14
assert np.ptp(b) <= D+1.e-14 and np.count_nonzero(u) == r
assert 2*r < L and np.max(abs(u-(-u))) == 2*(D+2*e)
print('Section 5. Zero residual data give scalar radius', D+2*e)

# A source with two onset times and two known rates. Compute reduced
# moments by integration by parts. Reconstruct the repeated roots
# and fit their two amplitudes. The recurrence degree is four here.
alpha = np.array([0.45,1.2])
a = np.array([[1.1,0.3],[-0.5,1.35]])
tau = np.array([0.175,0.610])
kseq = np.arange(1,9)
zeta = np.exp(-2j*np.pi*tau)
def basis(nodes):
    return np.column_stack([z**kseq * (2j*np.pi*kseq + al)
                            for z in nodes for al in alpha[::-1]])
# Recover moments from the observed state and the measured generator term.
# The C^6 polynomial transition is flat through order six at both ends.
# Here m=d=2, so the integral uses derivatives only through order five.
from math import comb
from numpy.polynomial import Polynomial
def weak_moments():
    ramp = (Polynomial([0.,1.,-1.])**6).integ()
    ramp = ramp/ramp(1.)
    width = .15
    old = np.array([.5,-.65])
    gx,gw = np.polynomial.legendre.leggauss(48)
    edges = [0.,width/2,width,*tau,1.-width,1.-width/2,1.]
    output = np.zeros(len(kseq),dtype=complex)
    def primitive(x,amp):
        return (-np.expm1(-x[:,None]*alpha)/alpha)@amp
    for l,r in zip(edges[:-1],edges[1:]):
        x = (r+l)/2 + gx*(r-l)/2
        # Each summand is integrated analytically to build the state.
        # f=cos(3t), background .25+.6t, with an unknown offset and old tails.
        f = np.cos(3*x)
        y = 1.7 + .25*x + .3*x*x + np.sin(3*x)/3 + primitive(x,old)
        for t,row in zip(tau,a):
            y += primitive(np.maximum(0.,x-t),row)
        def cutoff(j):
            if l>=width and r<=1.-width:
                return float(j==0)
            left = r<=width
            u = (x if left else 1.-x)/width
            factor = ((1. if left else -1.)/width)**j
            if u.mean()<=.5:
                return factor*ramp.deriv(j)(u)
            return float(j==0)-factor*((-1)**j)*ramp.deriv(j)(1.-u)
        dchi=[cutoff(i) for i in range(6)]
        for index,k in enumerate(kseq):
            w = 2j*np.pi*k
            def psi(j):
                return np.exp(-w*x)*sum(comb(j,q)*(-w)**(j-q)*dchi[q]
                                       for q in range(j+1))
            def phi(j):
                return psi(4+j)-alpha.sum()*psi(3+j)+alpha.prod()*psi(2+j)
            output[index] -= (r-l)/2 * (gw@(phi(1)*y + phi(0)*f))/w**2
    return output
c = weak_moments()
delta = np.max(abs(c - basis(zeta)@a.ravel()))
assert delta < 1e-6, delta
print('Section 5. Maximum absolute error in eight measured reduced moments',delta)
hankel=np.array([c[i:i+4] for i in range(4)])
coef=np.linalg.solve(hankel,-c[4:])
roots=np.roots(np.r_[1.,coef[::-1]])
phases=np.sort((-np.angle(roots)/(2*np.pi))%1)
assert np.max(abs(phases-np.repeat(tau,2)))<1e-5
fitted=phases.reshape((2,2)).mean(1)
amps=np.linalg.lstsq(basis(np.exp(-2j*np.pi*fitted)),c,rcond=None)[0]
assert np.allclose(amps,a.ravel(),atol=1e-7)
print('Section 5. Reconstructed onset times',fitted)

# Projection ambiguity in the initial condition leaves the forcing visible.
M = np.array([[0.,1.],[0.,2.],[3.,0.]])
def targetgain(sub):
    b = sub[:,1]
    nuisance = sub[:,:1]
    return np.linalg.norm(b-nuisance@np.linalg.pinv(nuisance)@b)
best = np.inf
for i in range(1<<len(M)):
    S = np.array([(i>>j)&1 for j in range(len(M))],bool)
    best=min(best,np.hypot(targetgain(M[S]),targetgain(M[~S])))
assert abs(best-np.sqrt(5))<1e-11
print('Section 6. Sharp target stability constant',round(best,7))

# A full reachable span and trivial unobservable subspace need not suffice.
C = np.ones((1,2))
x = np.ones(2)
S = np.array([[0.,1.],[1.,0.]])
T = lambda t: np.diag([1.,np.exp(t)])
assert not np.allclose(T(1.),S@T(1.)@S)
assert np.linalg.matrix_rank(np.column_stack([x,T(1.)@x]))==2
assert np.linalg.matrix_rank(np.vstack([C,C@T(1.)]))==2
assert all(np.allclose(C@T(t)@x,C@S@T(t)@S@x) for t in np.linspace(0,3,61))
print('Section 7. Swapping coordinates preserves the data, with both ranks two.')

# A singular Gram matrix with redundant columns. The coefficients are
# still meaningful through the Moore-Penrose inverse.
V = np.array([[1., 1., 0.], [0., 0., 1.], [0., 0., 0.]])
G = V.T @ V
projection = V @ np.linalg.pinv(G) @ V.T
assert np.allclose(np.diag(projection), [1, 1, 0])
print('Section 3. Covered coordinate energies', np.diag(projection))

# The sign-opposite triangular sources hide exactly at sigma = K h^2/2.
h, K = 0.125, 8.
t = np.linspace(-h, h, 1001)
sigma = K*h*h/2
primitive = K*(h*t-0.5*t*np.abs(t))
assert np.isclose(np.max(abs(primitive)), sigma)
assert np.isclose(K*h, np.sqrt(2*K*sigma))
print('Section 4. Identical zero records, noise', sigma, 'and target values', (-K*h,K*h))

# The block response can be obtained from an attracting state without
# transforming the measurements into frequency coordinates.
p = np.array([0.25, -0.5])
B0 = np.array([[0.6,0.3],[0.,0.8]])
S = np.diag([0.25,0.5])
Z = np.linalg.solve(np.eye(2)-S,B0)
x = np.array([4.,-3.])
for i in range(90):
    x = S@x+B0@(p+0.6**i*np.array([1.,-1.]))
assert np.allclose(np.linalg.solve(Z,x),p)
print('Section 4. Limiting block input recovered',np.linalg.solve(Z,x))

# The isolation inequality in a near-collision of unit nodes.
z = np.exp(1j*np.array([0.1,0.7]))
w = np.exp(1j*np.array([0.1001,0.7002]))
amp = np.array([0.5,0.9])
mom = lambda a: np.array([np.sum(amp*a**i) for i in range(4)])
eps = np.max(abs(mom(z)-mom(w)))
radius = np.sqrt(8*eps/(min(amp)*abs(z[0]-z[1])))
actual = np.max(np.min(abs(z[:,None]-w[None,:]),axis=1))
assert actual <= radius < abs(z[0]-z[1])/2
print('Section 5. Chord discrepancy and certified upper estimate',actual,radius)

# An unstable observed coordinate, with contraction in the correction.
state = np.array([0.5,1.])
estimate = np.zeros(2)
step = lambda a: np.array([2*a[0]+np.sin(a[1]),a[1]/2])
for n in range(24):
    real = (1.,0.,-1.)[n%3]
    state = step(state)+np.array([real,0.])
    fit = state[0]-step(estimate)[0]
    estimate = step(estimate)+np.array([fit,0.])
    assert abs(fit-real) <= np.sqrt(5.)*0.5**n*np.sqrt(1.25)+1.e-8
assert abs(state[0])>1.e6 and abs(fit-real)<2.e-7
print('Section 6. State magnitude, last input error',abs(state[0]),abs(fit-real))
# A single impulsive jump of a two-coordinate mild trajectory. The true
# time is used by the simulator; the certificate sees only the two moments.
def jump_test():
    rates = np.array([0.6,1.5])
    initial = np.array([1.4,-0.8])
    spike = np.array([1.2,-0.35])
    background = np.array([-0.25,0.4])
    slope = np.array([0.007,-0.002])
    g = np.array([1.,0.5j])
    onset = 0.815
    dz, df, dk = 0.0004,0.0008,1e-9
    def state(t):
        decay = np.exp(-t*rates)
        free = decay*initial
        forced = (1-decay)*background/rates + slope*(t/rates-(1-decay)/rates**2)
        return free+forced+(spike*np.exp((onset-t)*rates) if t>=onset else 0.)
    def z(t):
        return g@state(t)+dz*np.exp(2j*np.pi*t)
    def q(t):
        return g@(-rates*state(t))+df*np.exp(4j*np.pi*t)
    def measured(k,n):
        nodes,weights = np.polynomial.legendre.leggauss(n)
        freq = 2j*np.pi*k
        def integrand(t):
            return np.exp(-freq*t)*(freq*z(t)-q(t))
        def average(l,r):
            return (r-l)/2*np.dot(weights,[integrand((l+r+v*(r-l))/2) for v in nodes])
        return z(1)-z(0)+average(0,onset)+average(onset,1)
    p,s = [measured(k,48) for k in (1,2)]
    assert max(abs(p-measured(1,72)),abs(s-measured(2,72)))<dk
    # The comparison is a consistency check for the chosen budget.
    # It does not certify a quadrature rule.
    eps = 2*dz+4*np.pi*dz+df+abs(g@slope)/2+dk
    assert abs(p)>eps
    phase = (s/p)/abs(s/p) if s!=0 else 1.
    u = -np.angle(phase)/(2*np.pi)
    estimate = u if u>0 else 1+u
    radius = eps/abs(p)
    assert radius<estimate<=1-radius
    assert abs(estimate-onset)<=radius
    assert abs(p/phase-g@spike)<=5*eps
    assert abs(p)-eps<=abs(g@spike)
    print('Section 5. Measured onset, time error, radius, amplitude error and bound',
          np.round([estimate,abs(estimate-onset),radius,abs(p/phase-g@spike),5*eps],8))
jump_test()

# Count the integer intersections exactly without allocating a sparse infinite grid.
def sparse_counts():
    radii = [4]
    for _ in range(7):
        radii.append(radii[-1]**2)
    def count(a,b):
        return sum(max(0,min(2*r,b) - max(r,a) + 1) for r in radii)
    rows = []
    from math import isqrt
    for r in radii[2:-1]:
        q = r * isqrt(r)
        assert count(r,2*r) == r+1
        assert count(q//2,2*q) == 0
        rows.append((r, count(r,2*r), count(q//2,2*q)))
    print('Section 3. Counts at R and R^(3/2) for the first three tested scales', rows[:3])
sparse_counts()

# A periodic source and its signed integral for an arbitrary number of periods.
def periodic_noise_check():
    h, K = 0.75, 2.
    t = np.linspace(-10*h,10*h,4001)
    d = np.abs((t+2*h) % (4*h)-2*h)
    u = K*(h-d)
    z = (t+h) % (2*h) - h
    sign = (-1.)**np.floor((t+h)/(2*h))
    x = K*sign*z*(h-np.abs(z)*0.5)
    hstep = t[1]-t[0]
    assert np.max(np.abs(np.diff(x)-hstep*(u[:-1]+u[1:])/2)) < 1e-12
    assert np.max(np.abs(x)) <= K*h**2/2 + 1e-12
    assert np.allclose(u[800:],u[:-800]) and np.allclose(x[800:],x[:-800])
    assert np.isclose(u[len(t)//2],K*h)
    print('Section 4. Five periods, maximum primitive, opposite peak values',
          np.max(np.abs(x)), (-K*h,K*h))
periodic_noise_check()

# Check the exact overlap formula and lower estimate for a finite block example.
def block_check():
    n, width, rho = 35, 8, 0.12
    j = np.arange(n)
    q = rho**np.abs(j[:,None]-j)
    z = np.arange(n+width-1)
    m = ((z[:,None] >= j) & (z[:,None] < j + width)).astype(float)
    assert np.array_equal(m.T@m,np.maximum(0,width-np.abs(j[:,None]-j)))
    a = min(np.linalg.eigvalsh(q[p:p+width,p:p+width])[0] for p in range(n-width+1))
    floor = a - 2*rho/(1-rho)**2/width
    actual = np.linalg.eigvalsh(q)[0]
    assert 0 < floor <= actual
    print('Section 3. Block estimate and finite least eigenvalue',round(floor,8),round(actual,8))
block_check()
# Check the formulas behind the three Wolfram Cloud illustrations.
def heat_modes():
    tstar=np.log(9)/8
    t=np.linspace(0.,3.,901)
    midpoint=lambda s: np.exp(-s)-np.exp(-9*s)
    assert abs(np.exp(-tstar)-9*np.exp(-9*tstar))<1e-13
    assert midpoint(tstar)>=np.max(midpoint(t)) and midpoint(0)==0
    for a,b in [(0.,0.31),(0.3,0.9),(0.,1.2),(0.72,0.7201)]:
        det=np.linalg.det([[np.exp(-a),-np.exp(-9*a)],[np.exp(-b),-np.exp(-9*b)]])
        assert det>0 and abs(det-np.exp(-9*a-b)*(-np.expm1(-8*(b-a))))<1e-12
    print("Figure 1. Peak time and midpoint reading", round(tstar,8),round(midpoint(tstar),8))

def tail_and_band():
    t=np.linspace(0.,24.,1201)
    w=np.array([1.,np.sqrt(2)])
    c=np.array([.75,-.4j])
    osc=np.exp(1j*t[:,None]*w)
    p=(osc@c).real
    u=(osc@(c*(1+1j*w))).real
    d=(osc@(1j*w*c)).real
    assert np.allclose(p,.75*np.cos(t)+.4*np.sin(np.sqrt(2)*t))
    assert np.max(abs(u-p-d))<1e-12
    y=p+1.6*np.exp(-t/4)
    assert abs(y[-1]-p[-1])<.004
    lower=np.min(abs(1/(1+1j*np.linspace(-3.,3.,4097))))
    assert abs(lower-1/np.sqrt(10))<1e-13
    print("Figure 2. Final residual and minimum band gain",round(y[-1]-p[-1],8),round(lower,8))

def crossed_clocks():
    j,k=np.meshgrid(np.arange(6),np.arange(5))
    t=j+k*np.sqrt(2)
    w=2*np.pi*np.array([0.,1.,1/np.sqrt(2),1+1/np.sqrt(2)])
    measured=np.abs(np.exp(1j*t[...,None]*w)@np.array([1.,-1.,-1.,1.]))
    predicted=4*np.abs(np.sin(np.pi*k*np.sqrt(2))*np.sin(np.pi*j/np.sqrt(2)))
    assert np.max(abs(measured-predicted))<1e-12
    assert np.max(measured[(j*k)==0])<1e-12
    assert np.min(measured[(j*k)!=0])>.5
    print("Figure 3. Magnitudes on the mixed grid, increasing row index")
    for row in measured:
        print(" ".join(f"{x:.2f}" for x in row))
heat_modes()
tail_and_band()
crossed_clocks()
print('All twenty-three finite checks passed.')

