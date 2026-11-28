# Theorem 2 (q even, eps < 1/q): finite-grid check of the certificate G(a,b) <= G(h,l) + 1e-12 on [0,3]^2 (plus a
# log-spaced grid near 0), and prints the predicted value -q(h log h + l log l). Not part of the proof. Python 3 + numpy.
import numpy as np
from math import log, sqrt
def phi(t): return np.where(t > 0, -t * np.log(np.maximum(t, 1e-300)), 0.0)
A = np.concatenate([np.linspace(0, 3, 3001), np.geomspace(1e-9, 1e-2, 500)])
a, b = np.meshgrid(A, A)
for q in [2, 4, 6, 8]:
    for eps in [1e-3, 0.3 / q, 0.6 / q, 0.95 / q]:
        h = (1 + sqrt(1 - q * eps)) / q; l = (1 - sqrt(1 - q * eps)) / q
        lam = log(h / l) / (h - l); al = -log(h) - 1 - lam * l
        G = phi(a) + phi(b) - al * (a + b) - lam * a * b
        g0 = float(phi(np.array(h)) + phi(np.array(l)) - al * (h + l) - lam * h * l)
        assert G.max() <= g0 + 1e-12, (q, eps)
        print(f"q={q} eps={eps:.5f}: max_grid G - G(h,l) = {G.max() - g0:.2e} <= 1e-12; "
              f"predicted value -q(h log h + l log l) = {-q * (h * log(h) + l * log(l)):.6f}")
print("OK")
