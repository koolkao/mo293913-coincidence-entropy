# Theorem 1 (eps >= 1/q): compare the closed form 2H(alpha, beta, ..., beta) with (i) the best two-level laws and
# (ii) SLSQP over all pairs (p, r) with <p,r> = eps (60 random starts). Finite numerical runs at interior eps;
# not part of the proof. Python 3 + numpy + scipy.
import numpy as np
from scipy.optimize import brentq, minimize
def H(p): p = p[p > 0]; return -(p * np.log(p)).sum()
def formula(q, eps):
    a = (1 + np.sqrt((q - 1) * (q * eps - 1))) / q; b = (1 - a) / (q - 1)
    return 2 * H(np.array([a] + [b] * (q - 1)))
def twolevel(q, l, eps):
    # l atoms p1, q-l atoms p2 (p1 > p2), l p1 + (q-l) p2 = 1, l p1^2 + (q-l) p2^2 = eps
    f = lambda p1: l * p1**2 + (q - l) * ((1 - l * p1) / (q - l))**2 - eps
    lo = 1 / q; hi = 1 / l
    if f(hi) < 0 or f(lo) > 0: return None
    p1 = brentq(f, lo + 1e-15, hi); p2 = (1 - l * p1) / (q - l)
    return 2 * H(np.array([p1] * l + [p2] * (q - l)))
print("(i) two-level laws: best l and value; l = 1 is the hypothesis")
for q in [2, 3, 4, 5, 6, 8, 10]:
    for eps in np.linspace(1 / q, 1, 12)[1:-1]:
        vals = {l: twolevel(q, l, eps) for l in range(1, q)}
        best = max((v, l) for l, v in vals.items() if v is not None)
        assert best[1] == 1 or best[0] <= vals[1] + 1e-9, (q, eps)
        assert abs(vals[1] - formula(q, eps)) < 1e-9
        print(q, round(eps, 3), "best l =", best[1], round(best[0], 6))
print("(ii) SLSQP over all (p, r)")
rng = np.random.default_rng(0)
for q in [2, 3, 4, 5, 6]:
    for eps in np.linspace(1 / q, 1, 8)[1:-1]:
        hyp = formula(q, eps); best = None
        for s in range(60):
            x0 = np.log(rng.dirichlet(np.ones(2 * q) * 0.5) + 1e-3)
            def unpack(z):
                a = np.exp(z[:q] - z[:q].max()); b = np.exp(z[q:] - z[q:].max()); return a / a.sum(), b / b.sum()
            obj = lambda z: -(H(unpack(z)[0]) + H(unpack(z)[1]))
            con = {'type': 'eq', 'fun': lambda z: unpack(z)[0] @ unpack(z)[1] - eps}
            r = minimize(obj, x0, constraints=[con], method='SLSQP', options={'maxiter': 500, 'ftol': 1e-12})
            if r.success and abs(con['fun'](r.x)) < 1e-8:
                best = -r.fun if best is None else max(best, -r.fun)
        assert best is not None, (q, eps)            # at least one feasible successful run
        assert abs(best - hyp) < 1e-6, (q, eps, best, hyp)
        print(q, round(eps, 3), "formula", round(hyp, 6), "SLSQP best", round(best, 6))
print("OK: every assertion passed")
