# direct mpmath evaluation of the four margins at a, for cross-checking odd_cusp's series (not part of the proof)
from mpmath import mp, mpf, log, findroot
import sys
mp.dps = 50
q = int(sys.argv[1]); a = mpf(sys.argv[2]); m = (q-1)//2; th = mpf(m)/q
g = lambda t, x: x*log((1+(1-t)*x)/(1-t*x))
b = findroot(lambda b: g(1-th, b)-g(th, a), a)
P1 = 1+(1-th)*a; P3 = 1-th*a; R1 = 1-(1-th)*b; R3 = 1+th*b; L = log(P1/P3)/b
u1, u3, v1, v3 = L*P1, L*P3, L*R1, L*R3
s0 = (u3+v3+log(u3*v3))/2; w = findroot(lambda w: w+log(w)-s0, 1)
M = [1-u1*v1, 1-u3*v3, (1+u1)*(1+v1)-(1+u3)*(1+v3), (1+u3)*(1+v3)-(1+w)**2]
print("B =", mp.nstr(b/a, 25))
for x in M: print(mp.nstr(x, 25))
