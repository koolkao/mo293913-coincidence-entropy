import numpy as np
from scipy.optimize import brentq, minimize
def H(p): p=p[p>0]; return -(p*np.log(p)).sum()
def twolevel(q,l,eps):
    # l atoms p1, q-l atoms p2, l p1+(q-l)p2=1, l p1^2+(q-l) p2^2=eps, p1>p2
    # p1 = 1/q + d*(q-l)/... solve: p1=(1+ (q-l)t)/q? param by p1
    f=lambda p1: l*p1**2+(q-l)*((1-l*p1)/(q-l))**2-eps
    lo=1/q; hi=1/l
    if f(hi)<0 or f(lo)>0: return None
    p1=brentq(f,lo+1e-15,hi); p2=(1-l*p1)/(q-l)
    p=np.array([p1]*l+[p2]*(q-l)); return 2*H(p)
for q in [3,4,5,6,8,10]:
    for eps in np.linspace(1/q,1,12)[1:-1]:
        vals={l:twolevel(q,l,eps) for l in range(1,q)}
        best=max((v,l) for l,v in vals.items() if v is not None)
        flag="" if best[1]==1 else "  <-- l=%d beats l=1 by %.3g"%(best[1],best[0]-vals[1])
        print(q,round(eps,3),best[1],round(best[0],5),flag)
print("asym search")
rng=np.random.default_rng(0)
for q in [3,4,5,6]:
    for eps in np.linspace(1/q,1,8)[1:-1]:
        hyp=twolevel(q,1,eps); best=-1
        for s in range(60):
            x0=np.log(rng.dirichlet(np.ones(2*q)*0.5)+1e-3)
            def unpack(z):
                a=np.exp(z[:q]); b=np.exp(z[q:]); return a/a.sum(), b/b.sum()
            obj=lambda z: -(H(unpack(z)[0])+H(unpack(z)[1]))
            con={'type':'eq','fun':lambda z: unpack(z)[0]@unpack(z)[1]-eps}
            r=minimize(obj,x0,constraints=[con],method='SLSQP',options={'maxiter':500,'ftol':1e-12})
            if r.success and abs(con['fun'](r.x))<1e-8: best=max(best,-r.fun)
        print(q,round(eps,3),"hyp",round(hyp,6),"num",round(best,6),"DIFF" if best>hyp+1e-7 else "")
