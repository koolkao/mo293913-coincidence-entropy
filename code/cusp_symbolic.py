"""cusp_symbolic.py (MO 293913, NOTE.md, Lemma C): exact symbolic (sympy, rational arithmetic) Taylor coefficients in a of
the four margins at a = 0, with theta a SYMBOL.  Variables as in code/odd_cusp.c: kappa(x) = sum_n l_{n+1} x^n,
l_n = (th^n - (th-1)^n)/n; B = b/a solves B^2 kappa(-aB) = kappa(a); L = kappa(a)/B; u_k = L P_k, v_k = L R_k;
w + log w = (u3 + v3 + log(u3 v3))/2.  Checks that the coefficients of a^0..a^{v-1} vanish identically in theta
(v = 2 for H2, 4 for H3, H4) and that the leading coefficients equal the closed forms of NOTE.md, Lemma C.  Exits 0 and prints VERIFIED only if all checks hold.
run: python3 cusp_symbolic.py   (needs sympy)"""
import sys
import sympy as sp
a, th = sp.symbols('a theta')
N = 6                       # work modulo a^N
def trunc(e):
    e = sp.expand(e)
    return sum(e.coeff(a, k)*a**k for k in range(N))
def kappa(X):
    # X has no constant term (as a series in a), so terms n < N suffice modulo a^N
    return trunc(sum(((th**(n+1) - (th-1)**(n+1))/(n+1))*X**n for n in range(N)))
def log1p_series(X):   # log(1+X), X without constant term
    return trunc(sum((-1)**(k+1)*X**k/k for k in range(1, N)))
Ka = kappa(a)
bs = sp.symbols('b1:%d' % N)
B = 1 + sum(bs[k-1]*a**k for k in range(1, N))
F = trunc(B**2*kappa(trunc(-a*B)) - Ka)
sol = {}
for k in range(1, N):
    ck = sp.expand(F.coeff(a, k).subs(sol))
    s = sp.solve(ck, bs[k-1])
    assert len(s) == 1
    sol[bs[k-1]] = sp.factor(s[0])
B = trunc(B.subs(sol))
assert trunc(B**2*kappa(trunc(-a*B)) - Ka) == 0
Binv = trunc(sum((1-B)**k for k in range(N)))       # 1/B, B(0) = 1
L = trunc(Ka*Binv)
P1, P3 = 1 + (1-th)*a, 1 - th*a
R1, R3 = 1 - (1-th)*a*B, 1 + th*a*B
u1, u3, v1, v3 = [trunc(L*x) for x in (P1, P3, R1, R3)]
M = {}
M['H2(k=1)'] = trunc(1 - u1*v1)
M['H2(k=3)'] = trunc(1 - u3*v3)
M['H3'] = trunc((1+u1)*(1+v1) - (1+u3)*(1+v3))
s0 = trunc((u3 + v3 + log1p_series(trunc(u3*v3 - 1)))/2)
ws = sp.symbols('w1:%d' % N)
W = 1 + sum(ws[k-1]*a**k for k in range(1, N))
E = trunc(W + log1p_series(trunc(W - 1)) - s0)
wsol = {}
for k in range(1, N):
    ck = sp.expand(E.coeff(a, k).subs(wsol))
    s = sp.solve(ck, ws[k-1]); assert len(s) == 1
    wsol[ws[k-1]] = sp.factor(s[0])
W = trunc(W.subs(wsol))
M['H4'] = trunc((1+u3)*(1+v3) - (1+W)**2)
val = {'H2(k=1)': 2, 'H2(k=3)': 2, 'H3': 4, 'H4': 4}
expect = {'H2(k=1)': (2-3*th)/6, 'H2(k=3)': (3*th-1)/6, 'H3': (1-2*th)/24, 'H4': th**2*(-3*th**2+6*th-2)/24}
ok = True
for k, e in M.items():
    v = val[k]
    zero = all(sp.simplify(e.coeff(a, j)) == 0 for j in range(v))
    lead = sp.factor(e.coeff(a, v))
    match = sp.simplify(lead - expect[k]) == 0
    print(f"{k}: coefficients a^0..a^{v-1} identically 0: {zero}; a^{v} coefficient = {lead}; equals {expect[k]}: {match}")
    ok = ok and zero and match
print("VERIFIED" if ok else "NOT VERIFIED")
sys.exit(0 if ok else 1)
