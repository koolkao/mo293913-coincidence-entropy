import numpy as np
from scipy.optimize import minimize
def H(p): p=p[p>1e-300]; return -(p*np.log(p)).sum()
rng=np.random.default_rng(0)
for q in [2,3,4,5,6]:
    for eps in np.linspace(0,1/q,6)[1:-1]:
        best=(-1,None)
        for s in range(80):
            x0=np.log(rng.dirichlet(np.ones(2*q)*0.5)+1e-3)
            def unpack(z):
                a=np.exp(z[:q]-z[:q].max()); b=np.exp(z[q:]-z[q:].max()); return a/a.sum(), b/b.sum()
            obj=lambda z: -(H(unpack(z)[0])+H(unpack(z)[1]))
            con={'type':'eq','fun':lambda z: unpack(z)[0]@unpack(z)[1]-eps}
            r=minimize(obj,x0,constraints=[con],method='SLSQP',options={'maxiter':800,'ftol':1e-13})
            if r.success and abs(con['fun'](r.x))<1e-9 and -r.fun>best[0]: best=(-r.fun,unpack(r.x))
        p,rr=best[1]; o=np.argsort(-p)
        print(q,round(eps,4),round(best[0],6),"p",np.round(p[o],4),"r",np.round(rr[o],4))
