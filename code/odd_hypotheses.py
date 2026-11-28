# Theorem 3 hypotheses (H1)-(H4) at the best balanced two-block layout, odd q (mpmath, 40 digits; NOT interval-certified).
# usage: python3 odd_hypotheses.py 7,9,11
import sys, numpy as np, mpmath as mp
from scipy.optimize import minimize_scalar
mp.mp.dps=40

def phin(t): return np.where(t>0,-t*np.log(np.where(t>0,t,1.0)),0.0)
def psi(vals,mults,eps,it=90):
    """vals: list of arrays (same shape), mults: list of ints. returns Psi (=-inf if infeasible)."""
    vals=[np.asarray(v,float) for v in vals]
    pmin=np.minimum.reduce(vals)
    feas=(pmin<eps)&np.all([v>=0 for v in vals],axis=0)
    lo=np.full(pmin.shape,-30.0); hi=np.full(pmin.shape,25.0)   # log(lam)
    def s(L):
        lam=np.exp(L); 
        e=[np.exp(-lam*(v-pmin)) for v in vals]
        Z=sum(n*ei for n,ei in zip(mults,e)); return sum(n*v*ei for n,v,ei in zip(mults,vals,e))/Z-eps
    for _ in range(it):
        mid=(lo+hi)/2; sm=s(mid); lo=np.where(sm>0,mid,lo); hi=np.where(sm>0,hi,mid)
    lam=np.exp((lo+hi)/2)
    Z=sum(n*np.exp(-lam*(v-pmin)) for n,v in zip(mults,vals))
    inner=np.log(Z)-lam*pmin+lam*eps
    H=sum(n*phin(v) for n,v in zip(mults,vals))
    return np.where(feas,H+inner,-np.inf), lam

def two(q,k,eps,N=400001):
    x=np.linspace(0,1/k,N)[1:-1]; y=(1-k*x)/(q-k)
    v,_=psi([x,y],[k,q-k],eps); i=int(np.nanargmax(v)); h=x[1]-x[0]
    f=lambda t: -float(psi([np.array([t]),np.array([(1-k*t)/(q-k)])],[k,q-k],eps)[0][0])
    r=minimize_scalar(f,bounds=(max(x[i]-2*h,1e-15),min(x[i]+2*h,1/k-1e-15)),method='bounded',options={'xatol':1e-15})
    return max(v[i],-r.fun), r.x
def phi(t): return -t*mp.log(t)
def solve(q,eps):
    m=(q-1)//2
    V,a=two(q,m,float(eps)); b=(1-m*a)/(m+1)
    # get r-values from psi: r ~ exp(-lam p); use the 4-equation system
    _,lam=psi([np.array([a]),np.array([b])],[m,m+1],float(eps)); lam=float(lam[0])
    Z=m*np.exp(-lam*a)+(m+1)*np.exp(-lam*b); c=np.exp(-lam*a)/Z; d=np.exp(-lam*b)/Z
    # unknowns x1,x3,y1,y3 (T1 = m copies)
    f=lambda x1,x3,y1,y3: [m*x1+(m+1)*x3-1, m*y1+(m+1)*y3-1, m*x1*y1+(m+1)*x3*y3-eps,
                           mp.log(x3/x1)*(x1-x3)-mp.log(y3/y1)*(y1-y3)]
    x1,x3,y1,y3=mp.findroot(f,(mp.mpf(a),mp.mpf(b),mp.mpf(c),mp.mpf(d)))
    if x1<y1: x1,y1,x3,y3=y1,x1,y3,x3   # orient: T1 has p>r
    return m,x1,y1,x3,y3,mp.mpf(V)
def hyp(q,eps):
    m,x1,y1,x3,y3,V=solve(q,eps)
    lam=mp.log(x3/x1)/(y1-y3); al=-mp.log(x1)-1-lam*y1; be=-mp.log(y1)-1-lam*x1
    G=lambda x,y: phi(x)+phi(y)-al*x-be*y-lam*x*y
    s=mp.findroot(lambda s: -2*mp.log(s)-2-(al+be)-2*lam*s,(x3+y3)/2)
    kkt=max(abs(v) for v in [-mp.log(x3)-1-al-lam*y3,-mp.log(y3)-1-be-lam*x3])
    H1=lam>0 and x1>y1 and x3<y3
    H2=max(lam**2*x1*y1,lam**2*x3*y3)
    H3=G(x1,y1)-G(x3,y3)
    H4=G(x3,y3)-G(s,s)
    return H1,H2,H3,H4,kkt
for q in [int(t) for t in (sys.argv[1] if len(sys.argv)>1 else '7').split(',')]:
    ks=[mp.mpf(j)/1000 for j in (1,2,5)]+[mp.mpf(j)/100 for j in range(1,100)]+[mp.mpf(1)-mp.mpf(10)**-e for e in (3,4,5)]
    bad=0; w2=0; w4=None
    for k in ks:
        H1,H2,H3,H4,kkt=hyp(q,k/q)
        ok=H1 and H2<1 and H3>0 and H4>0 and kkt<mp.mpf(10)**-30
        if not ok: bad+=1; print("FAIL",q,float(k),H1,float(H2),float(H3),float(H4),float(kkt),flush=True)
        w2=max(w2,H2); r=H4/H3
        if w4 is None or r<w4: w4=r; arg=k
    print(f"q={q} points={len(ks)} fails={bad} max lam^2xy={float(w2):.6f} min H4/H3={mp.nstr(w4,5)} at eps*q={float(arg)}",flush=True)
