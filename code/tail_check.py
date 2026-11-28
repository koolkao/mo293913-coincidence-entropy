"""tail_check.py (MO 293913, NOTE.md Lemma T): certified (python-flint / Arb ball arithmetic) check of the numerical
constants in the proof of Lemma T (the end eps -> 0, y = g_theta(a) >= 15, theta in [3/7, 1/2)).
Every bound used in the proof is a decreasing function of y on [15, oo) (shown in the text), so it is evaluated at
y = 15 here.  Prints CERTIFIED and exits 0 only if every comparison is certified.
run: solver-python tail_check.py"""
import sys
from flint import arb, ctx
ctx.prec = 200
ok = True
def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name)
    ok = ok and cond
y = arb(15); th0 = arb(3)/7
E = (-th0*y).exp()                 # e^{-3y/7}
pbar = E/th0                       # P3 < e^{-th y}/th <= (7/3) e^{-3y/7}
rbar = 2*(-y/2).exp()              # R1 < e^{-(1-th)y}/(1-th) < 2 e^{-y/2}
check("P3 bound 0.00377", pbar < arb("0.00377"))
check("R1 bound 0.00111", rbar < arb("0.00111"))
D = (1-arb("0.00377"))*(1-arb("0.00111"))
check("D > 0.9951", D > arb("0.9951"))
D = arb("0.9951")
H2 = y**2*E/4/D**2                 # u1v1, u3v3 < th(1-th) y^2 e^{-3y/7}/D^2 <= y^2 e^{-3y/7}/(4 D^2)
check("(H2): u_k v_k < 0.0918 < 1", H2 < arb("0.0918"))
u3 = arb(4)/7*y*E/D                # u3 = L P3 < (1-th) y e^{-th y}/D
v1 = y/2*(-y/2).exp()/D            # v1 = L R1 < th y e^{-(1-th) y}/D
c = -D.log() + (u3+v1)/2           # s0 < log(y/2) + c
check("s0 slack c < 0.01396", c < arb("0.01396"))
W = (1+th0*y).sqrt()-1             # W* at theta = 3/7
check("(H4): f(W*) - log(y/2) > c", W + W.log() - (y/2).log() > c)
H3 = arb(4)/3*E + (1+arb("0.00111")/3)*y*E/4/D   # (1-th)P3 + L th P3 + L delta P3 R1
check("(H3): bound 0.00825 < 1/121", H3 < arb("0.00825") and H3 < arb(1)/121)
cc = arb("1.00000004e-8")          # q eps <= cc  =>  y >= 2(1-cc) log(1/cc) >= 15
check("link: q eps <= 1.00000004e-8 implies y >= 2(1-c)log(1/c) > 36 >= 15", 2*(1-cc)*(1/cc).log() > 36)
print("CERTIFIED" if ok else "NOT CERTIFIED")
sys.exit(0 if ok else 1)
