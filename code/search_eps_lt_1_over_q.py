# eps < 1/q: SLSQP over all pairs (p, r) with <p,r> = eps (80 random starts, four interior eps per q).
# For even q it asserts agreement with Theorem 2, -q(h log h + l log l), to 1e-6. For odd q it only prints the
# best candidate found (rounded), with no claim of optimality. Finite numerical runs; not part of the proofs.
import numpy as np
from math import log, sqrt
from scipy.optimize import minimize
def H(p): p = p[p > 1e-300]; return -(p * np.log(p)).sum()
rng = np.random.default_rng(0)
for q in [2, 3, 4, 5, 6]:
    for eps in np.linspace(0, 1 / q, 6)[1:-1]:
        best = (-1, None)
        for s in range(80):
            x0 = np.log(rng.dirichlet(np.ones(2 * q) * 0.5) + 1e-3)
            def unpack(z):
                a = np.exp(z[:q] - z[:q].max()); b = np.exp(z[q:] - z[q:].max()); return a / a.sum(), b / b.sum()
            obj = lambda z: -(H(unpack(z)[0]) + H(unpack(z)[1]))
            con = {'type': 'eq', 'fun': lambda z: unpack(z)[0] @ unpack(z)[1] - eps}
            r = minimize(obj, x0, constraints=[con], method='SLSQP', options={'maxiter': 800, 'ftol': 1e-13})
            if r.success and abs(con['fun'](r.x)) < 1e-9 and -r.fun > best[0]: best = (-r.fun, unpack(r.x))
        assert best[1] is not None, (q, eps)
        p, rr = best[1]; o = np.argsort(-p)
        line = f"{q} {eps:.4f} best {best[0]:.6f}"
        if q % 2 == 0:
            h = (1 + sqrt(1 - q * eps)) / q; l = (1 - sqrt(1 - q * eps)) / q
            thm = -q * (h * log(h) + l * log(l))
            assert abs(best[0] - thm) < 1e-6, (q, eps, best[0], thm)
            line += f" Theorem2 {thm:.6f}"
        print(line, "p", np.round(p[o], 4), "r", np.round(rr[o], 4))
print("OK: every assertion passed")
