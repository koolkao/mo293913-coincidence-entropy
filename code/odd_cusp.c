/* odd_cusp.c (MO 293913, NOTE.md "The end ranges"): certifies (H2)-(H4) of Theorem 3 along the balanced two-block
   KKT family for ALL a in (0, a1], i.e. at the cusp eps -> 1/q, for one odd q >= 7.

   Variables (NOTE.md, "Certified ranges"): theta = m/q, P1 = 1+(1-th)a, P3 = 1-th a, R1 = 1-(1-th)b, R3 = 1+th b,
   g_t(x) = x log((1+(1-t)x)/(1-tx)), b = b(a) the root of g_{1-th}(b) = g_th(a), L = log(P1/P3)/b, u_k = L P_k, v_k = L R_k.
   Write lambda(x) = log((1+(1-th)x)/(1-th x)) = x kappa(x), kappa(x) = sum_{n>=0} l_{n+1} x^n,
   l_n = (th^n - (th-1)^n)/n.  Since g_{1-th}(x) = g_th(-x), b = a*B with B = B(a) the positive root of
        F(a,B) := B^2 kappa(-aB) - kappa(a) = 0,            B(0) = 1,
   and L = kappa(a)/B.  These formulas have no removable singularity at a = 0, so every margin
        M0 = 1 - u1 v1, M1 = 1 - u3 v3, M2 = (1+u1)(1+v1) - (1+u3)(1+v3), M3 = (1+u3)(1+v3) - (1+w)^2,
   (w + log w = (u3 + v3 + log(u3 v3))/2) is a real-analytic function of a on a neighbourhood of [0, a1].

   Method.  (i) The Taylor coefficients c_0..c_{N-1} of each margin at a = 0 are computed EXACTLY in Q (FLINT fmpq_poly:
   power-series Newton iterations; inside them kappa is truncated at degree N, exact mod a^{N+1} since its argument has
   no constant term; kappa(a) itself is needed only mod a^N).  The program checks c_k = 0 exactly
   for k < v (v = 2 for M0, M1 and v = 4 for M2, M3) and c_v > 0.
   (ii) The Lagrange remainder: M(a) = sum_{k<N} c_k a^k + (M^(N)(xi)/N!) a^N with xi in (0,a).  An enclosure R_N of
   M^(N)(xi)/N! for all xi in [0, a1] is the N-th Taylor coefficient computed in Arb ball arithmetic at the ball point
   A = [0, a1]: a(t) = A + t, every operation is a ball power-series operation (mullow, div_series, log_series), the
   implicit functions B and w get certified value enclosures (sign checks) and their higher Taylor coefficients from the
   exact linear recursion  coef_k(equation) = (d equation/d value) * coef_k + r_k(lower coefficients), and kappa is evaluated by Horner on its first K+1 coefficients plus a rigorous tail bound per
   coefficient (majorant series, see kappa_ball).
   (iii) p(a) = sum_{k=v}^{N-1} c_k a^{k-v} + R_N a^{N-v} is shown > 0 on [0, a1] by Arb evaluation on sub-boxes
   (bisection), so M(a) = a^v p(a) > 0 for 0 < a <= a1.
   (iv) The overlap with odd_certify.c: a certified upper bound on q eps(a1) = 1 - th(1-th) a1^2 B(a1) is compared with
   the exact claim (argument claim_hi, e.g. 9999/10000).  Since q eps(a) is continuous, decreasing, and -> 1 as a -> 0,
   every eps with claim_hi <= q eps < 1 is q eps(a) for some a in (0, a1].
   Prints CERTIFIED and exits 0 only if (i)-(iv) all succeed.

   build: cc -O2 odd_cusp.c -lflint -lmpfr -lgmp -lm
   usage: ./odd_cusp q a1 N claim_hi        e.g.  ./odd_cusp 7 0.0207 10 9999/10000
   (q = 3, 5 are accepted as negative tests: there the (H4) coefficient c_4 < 0 and the run is NOT CERTIFIED.)
   Test mode (never certifies, exit 3): CUSP_EVAL=<a> ./odd_cusp q a1 N claim prints ball values of B and the margins at a. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <flint/fmpq.h>
#include <flint/fmpq_poly.h>
#include <flint/arb.h>
#include <flint/arb_poly.h>
#define PREC 256
#define KTERMS 160          /* kappa: Horner on l_1..l_{KTERMS+1}; tail bounded rigorously */
static int Q, M_; static fmpq_t TH;  static arb_t THb, OMb;   /* theta, 1-theta */
static fmpq *LQ; static arb_ptr LB;  /* l_{n+1}, n = 0..KTERMS, exact and as balls */

/* ---------------- exact part (series at a = 0) ---------------- */
static void kappa_q(fmpq_poly_t r, const fmpq_poly_t X, slong n){ /* r = kappa(X) mod t^n, X(0) = 0 */
  fmpq_poly_zero(r); for(slong k=n-1;k>=0;k--){ fmpq_poly_mullow(r,r,X,n); fmpq_poly_t c; fmpq_poly_init(c);
    fmpq_poly_set_fmpq(c,LQ+k); fmpq_poly_add(r,r,c); fmpq_poly_clear(c); } }
static void margins_q(fmpq_poly_t Mq[4], slong n){
  fmpq_poly_t a,B,X,K,Kd,Xd,Ka,F,Fp,T,T2,L,P1,P3,R1,R3,u1,u3,v1,v3,S0,W,one;
  fmpq_poly_struct *all[]={a,B,X,K,Kd,Xd,Ka,F,Fp,T,T2,L,P1,P3,R1,R3,u1,u3,v1,v3,S0,W,one};
  for(int i=0;i<23;i++) fmpq_poly_init(all[i]);
  fmpq_t c; fmpq_init(c); fmpq_poly_set_si(one,1);
  fmpq_poly_set_coeff_si(a,1,1);
  kappa_q(Ka,a,n);
  fmpq_poly_set_si(B,1);
  for(int it=0;it<8;it++){            /* 2^8 > n: Newton doubles the correct order */
    fmpq_poly_mullow(X,a,B,n+1); fmpq_poly_neg(X,X);
    kappa_q(K,X,n+1); fmpq_poly_derivative(Kd,K); fmpq_poly_derivative(Xd,X); fmpq_poly_div_series(Kd,Kd,Xd,n); /* kappa'(X) */
    fmpq_poly_truncate(K,n);
    fmpq_poly_mullow(T,B,B,n); fmpq_poly_mullow(F,T,K,n); fmpq_poly_sub(F,F,Ka);        /* F = B^2 K - kappa(a) */
    fmpq_poly_mullow(Fp,B,K,n); fmpq_poly_scalar_mul_si(Fp,Fp,2);
    fmpq_poly_mullow(T2,T,Kd,n); fmpq_poly_mullow(T2,T2,a,n); fmpq_poly_sub(Fp,Fp,T2);  /* F_B = 2BK - a B^2 kappa'(X) */
    fmpq_poly_div_series(T,F,Fp,n); fmpq_poly_sub(B,B,T); }
  fmpq_poly_div_series(L,Ka,B,n);
  fmpq_one(c); fmpq_sub(c,c,TH);  /* 1-th */
  fmpq_poly_scalar_mul_fmpq(P1,a,c); fmpq_poly_add(P1,P1,one);
  fmpq_poly_scalar_mul_fmpq(P3,a,TH); fmpq_poly_sub(P3,one,P3);
  fmpq_poly_mullow(T,a,B,n);
  fmpq_poly_scalar_mul_fmpq(R1,T,c); fmpq_poly_sub(R1,one,R1);
  fmpq_poly_scalar_mul_fmpq(R3,T,TH); fmpq_poly_add(R3,R3,one);
  fmpq_poly_mullow(u1,L,P1,n); fmpq_poly_mullow(u3,L,P3,n); fmpq_poly_mullow(v1,L,R1,n); fmpq_poly_mullow(v3,L,R3,n);
  fmpq_poly_mullow(T,u1,v1,n); fmpq_poly_sub(Mq[0],one,T);
  fmpq_poly_mullow(T,u3,v3,n); fmpq_poly_sub(Mq[1],one,T);
  fmpq_poly_add(T,u1,one); fmpq_poly_add(T2,v1,one); fmpq_poly_mullow(K,T,T2,n);
  fmpq_poly_add(T,u3,one); fmpq_poly_add(T2,v3,one); fmpq_poly_mullow(Kd,T,T2,n);    /* Kd = (1+u3)(1+v3) */
  fmpq_poly_sub(Mq[2],K,Kd);
  fmpq_poly_mullow(T,u3,v3,n); fmpq_poly_log_series(S0,T,n); fmpq_poly_add(S0,S0,u3); fmpq_poly_add(S0,S0,v3);
  fmpq_poly_scalar_div_si(S0,S0,2);
  fmpq_poly_set_si(W,1);
  for(int it=0;it<8;it++){ fmpq_poly_log_series(T,W,n); fmpq_poly_add(T,T,W); fmpq_poly_sub(T,T,S0);
    fmpq_poly_inv_series(T2,W,n); fmpq_poly_add(T2,T2,one); fmpq_poly_div_series(T,T,T2,n); fmpq_poly_sub(W,W,T); }
  fmpq_poly_add(T,W,one); fmpq_poly_mullow(T,T,T,n); fmpq_poly_sub(Mq[3],Kd,T);
  for(int i=0;i<23;i++) fmpq_poly_clear(all[i]); fmpq_clear(c); }

/* ---------------- ball part (Taylor coefficients at a ball point) ---------------- */
static void abs_ub(arb_t r, const arb_t x){ arb_t t; arb_init(t); arb_abs(t,x); arb_get_ubound_arf(arb_midref(r),t,PREC);
  mag_zero(arb_radref(r)); arb_clear(t); }
/* r = kappa(X) mod t^n for a ball series X (any constant term with |X| small).  Horner on l_1..l_{KTERMS+1}.
   Tail T(x) = sum_{k>KTERMS} l_{k+1} x^k, |l_{k+1}| <= 2 rho^{k+1}/(k+1) <= 2 rho^{k+1}, rho = 1-th.  Coefficient j (< n) of
   T(X(t)) depends only on X mod t^n, and |coef_j T(X)| <= That(Xhat(tau))/tau^j with Xhat(tau) = sum_i |X_i| tau^i
   (majorant), That(x) = sum_{k>K} 2 rho^{k+1} x^k = 2 rho (rho x)^{K+1}/(1 - rho x), valid if rho*Xhat(tau) < 1.
   Returns 0 if the tail bound is not available. */
static int kappa_ball(arb_poly_t r, const arb_poly_t X, slong n){
  arb_poly_t c; arb_poly_init(c); arb_poly_zero(r);
  for(slong k=KTERMS;k>=0;k--){ arb_poly_mullow(r,r,X,n,PREC); arb_poly_set_arb(c,LB+k); arb_poly_add(r,r,c,PREC); }
  arb_t tau,xh,t,rho,tl; arb_init(tau); arb_init(xh); arb_init(t); arb_init(rho); arb_init(tl);
  arb_set_d(tau,0.5); arb_zero(xh); arb_t pw; arb_init(pw); arb_one(pw);
  for(slong i=0;i<arb_poly_length(X)&&i<n;i++){ abs_ub(t,arb_poly_get_coeff_ptr(X,i)); arb_addmul(xh,t,pw,PREC); arb_mul(pw,pw,tau,PREC); }
  arb_set(rho,OMb); arb_mul(t,rho,xh,PREC); int ok=0;
  { arb_t one; arb_init(one); arb_one(one);
    if(arb_lt(t,one)){ ok=1; arb_pow_ui(tl,t,KTERMS+1,PREC); arb_mul(tl,tl,rho,PREC); arb_mul_2exp_si(tl,tl,1);
      arb_sub(t,one,t,PREC); arb_div(tl,tl,t,PREC);                                   /* That(Xhat(tau)) */
      for(slong j=0;j<n;j++){ mag_t mg; mag_init(mg); arb_get_mag(mg,tl);
        if(arb_poly_length(r)<=j){ arb_poly_fit_length(r,j+1); for(slong i=arb_poly_length(r);i<=j;i++) arb_zero(r->coeffs+i); _arb_poly_set_length(r,j+1); }
        arb_add_error_mag(r->coeffs+j,mg); arb_div(tl,tl,tau,PREC); mag_clear(mg); } }
    arb_clear(one); }
  arb_clear(tau); arb_clear(xh); arb_clear(t); arb_clear(rho); arb_clear(tl); arb_clear(pw); arb_poly_clear(c); return ok; }
static void cpoly(arb_poly_t p, const arb_t c){ arb_poly_set_arb(p,c); }
/* G(B,A) = B^2 kappa(-A B) - kappa(A) (scalar balls); returns sign test result: -1 if certified <0, +1 if >0, 0 else */
static int Gsign(double Bd, const arb_t A){
  arb_poly_t X,K; arb_poly_init(X); arb_poly_init(K); arb_t B,t,u; arb_init(B); arb_init(t); arb_init(u);
  arb_set_d(B,Bd); arb_mul(t,A,B,PREC); arb_neg(t,t); cpoly(X,t); int s=0;
  if(kappa_ball(K,X,1)){ arb_mul(u,B,B,PREC); arb_mul(u,u,arb_poly_get_coeff_ptr(K,0),PREC);
    cpoly(X,A); if(kappa_ball(K,X,1)){ arb_sub(u,u,arb_poly_get_coeff_ptr(K,0),PREC);
      s= arb_is_negative(u)?-1:(arb_is_positive(u)?1:0); } }
  arb_poly_clear(X); arb_poly_clear(K); arb_clear(B); arb_clear(t); arb_clear(u); return s; }
/* enclosure [lo,hi] of B(a) for all a in A (G increasing in B): need G(lo,A) < 0 < G(hi,A) */
static double kd(double x){ double t=fmpq_get_d(TH); return fabs(x)<1e-8 ? 1+(2*t-1)*x/2 : log((1+(1-t)*x)/(1-t*x))/x; } /* guess only */
static int Bbracket(arb_t Bv, const arb_t A, double amid){
  /* unverified double guess of B(amid), then a certified bracket G(lo,A) < 0 < G(hi,A), widened until it holds */
  double lo0=0.5,hi0=1.5; for(int i=0;i<100;i++){ double md=0.5*(lo0+hi0); if(md*md*kd(-amid*md)<kd(amid)) lo0=md; else hi0=md; }
  double guess=0.5*(lo0+hi0), w=1e-15+0.2*mag_get_d(arb_radref(A));
  for(int tr=0;tr<80;tr++){ double lo=guess-w, hi=guess+w;
    if(Gsign(lo,A)<0 && Gsign(hi,A)>0){ arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi);
      arb_set_interval_arf(Bv,l,h,PREC); arf_clear(l); arf_clear(h); return 1; }
    w*=2; if(w>0.5) break; }
  return 0; }
static int wbracket(arb_t Wv, const arb_t S){ /* all roots of w + log w = s, s in S */
  arf_t sl,sh; arf_init(sl); arf_init(sh); arb_get_lbound_arf(sl,S,PREC); arb_get_ubound_arf(sh,S,PREC);
  double res[2]; int cert[2]={0,0}; arb_t C,Wb,f; arb_init(C); arb_init(Wb); arb_init(f);
  for(int sd=0;sd<2;sd++){ arb_set_arf(C,sd?sh:sl); double lo=1e-3,hi=1e3;
    for(int it=0;it<200;it++){ double mid=0.5*(lo+hi); if(mid<=lo||mid>=hi) break;
      arb_set_d(Wb,mid); arb_log(f,Wb,PREC); arb_add(f,f,Wb,PREC); arb_sub(f,f,C,PREC);
      if(arb_is_positive(f)){ hi=mid; if(sd) cert[1]=1; } else if(arb_is_negative(f)){ lo=mid; if(!sd) cert[0]=1; } else break; }
    res[sd]=sd?hi:lo; }
  /* lo end: certified f(lo) < 0 at s = sl; hi end: f(hi) > 0 at s = sh (f increasing in w) */
  arb_set_d(Wb,res[0]); arb_log(f,Wb,PREC); arb_add(f,f,Wb,PREC); arb_set_arf(C,sl); arb_sub(f,f,C,PREC); cert[0]=arb_is_negative(f);
  arb_set_d(Wb,res[1]); arb_log(f,Wb,PREC); arb_add(f,f,Wb,PREC); arb_set_arf(C,sh); arb_sub(f,f,C,PREC); cert[1]=arb_is_positive(f);
  arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,res[0]); arf_set_d(h,res[1]); arb_set_interval_arf(Wv,l,h,PREC);
  arf_clear(l); arf_clear(h); arf_clear(sl); arf_clear(sh); arb_clear(C); arb_clear(Wb); arb_clear(f); return cert[0]&&cert[1]; }
/* Taylor coefficients (orders 0..n-1) of the four margins at the ball point A; also Bv = enclosure of B on A */
static int margins_ball(arb_poly_t Mb[4], const arb_t A, double amid, slong n, arb_t Bval){
  arb_poly_t a,B,X,K,Kd,Xd,Ka,F,Fp,T,T2,L,P1,P3,R1,R3,u1,u3,v1,v3,S0,W,one;
  arb_poly_struct *all[]={a,B,X,K,Kd,Xd,Ka,F,Fp,T,T2,L,P1,P3,R1,R3,u1,u3,v1,v3,S0,W,one};
  for(int i=0;i<23;i++) arb_poly_init(all[i]);
  int ok=1; arb_t Bv,Wv; arb_init(Bv); arb_init(Wv);
  arb_poly_one(one); arb_poly_set_coeff_arb(a,0,A); arb_poly_set_coeff_si(a,1,1);
  if(!kappa_ball(Ka,a,n)){ ok=0; goto done; }
  if(!Bbracket(Bv,A,amid)){ ok=0; goto done; } if(Bval) arb_set(Bval,Bv);
  /* Higher coefficients by the linear recursion (no ball-Newton width doubling): with B_k := 0,
     coef_k F(B) = Fb * B_k + r_k where r_k depends only on B_0..B_{k-1} and Fb = dF/dB at t = 0
     = 2 B0 kappa(X0) - A B0^2 kappa'(X0), X0 = -A B0.  For each xi in A the true coefficients satisfy
     0 = Fb B_k + r_k, so B_k = -r_k/Fb (ball) encloses them. */
  arb_poly_set_arb(B,Bv);
  { arb_t X0,Fb,t1; arb_init(X0); arb_init(Fb); arb_init(t1);
    arb_mul(X0,A,Bv,PREC); arb_neg(X0,X0); arb_poly_zero(X); arb_poly_set_coeff_arb(X,0,X0); arb_poly_set_coeff_si(X,1,1);
    if(!kappa_ball(K,X,2)){ ok=0; goto done; }
    arb_mul(Fb,Bv,arb_poly_get_coeff_ptr(K,0),PREC); arb_mul_2exp_si(Fb,Fb,1);
    arb_mul(t1,Bv,Bv,PREC); arb_mul(t1,t1,A,PREC); arb_mul(t1,t1,arb_poly_get_coeff_ptr(K,1),PREC); arb_sub(Fb,Fb,t1,PREC);
    if(arb_contains_zero(Fb)){ ok=0; goto done; }
    for(slong k=1;k<n;k++){
      arb_poly_mullow(X,a,B,k+1,PREC); arb_poly_neg(X,X);
      if(!kappa_ball(K,X,k+1)){ ok=0; goto done; }
      arb_poly_mullow(T,B,B,k+1,PREC); arb_poly_mullow(F,T,K,k+1,PREC); arb_poly_sub(F,F,Ka,PREC);
      arb_div(t1,arb_poly_get_coeff_ptr(F,k),Fb,PREC); arb_neg(t1,t1); arb_poly_set_coeff_arb(B,k,t1); }
    arb_clear(X0); arb_clear(Fb); arb_clear(t1); }
  arb_poly_truncate(Ka,n); arb_poly_div_series(L,Ka,B,n,PREC);
  arb_poly_scalar_mul(P1,a,OMb,PREC); arb_poly_add(P1,P1,one,PREC);
  arb_poly_scalar_mul(P3,a,THb,PREC); arb_poly_sub(P3,one,P3,PREC);
  arb_poly_mullow(T,a,B,n,PREC);
  arb_poly_scalar_mul(R1,T,OMb,PREC); arb_poly_sub(R1,one,R1,PREC);
  arb_poly_scalar_mul(R3,T,THb,PREC); arb_poly_add(R3,R3,one,PREC);
  arb_poly_mullow(u1,L,P1,n,PREC); arb_poly_mullow(u3,L,P3,n,PREC); arb_poly_mullow(v1,L,R1,n,PREC); arb_poly_mullow(v3,L,R3,n,PREC);
  arb_poly_mullow(T,u1,v1,n,PREC); arb_poly_sub(Mb[0],one,T,PREC);
  arb_poly_mullow(T,u3,v3,n,PREC); arb_poly_sub(Mb[1],one,T,PREC);
  arb_poly_add(T,u1,one,PREC); arb_poly_add(T2,v1,one,PREC); arb_poly_mullow(K,T,T2,n,PREC);
  arb_poly_add(T,u3,one,PREC); arb_poly_add(T2,v3,one,PREC); arb_poly_mullow(Kd,T,T2,n,PREC);
  arb_poly_sub(Mb[2],K,Kd,PREC);
  arb_poly_mullow(T,u3,v3,n,PREC);
  if(!arb_is_positive(arb_poly_get_coeff_ptr(T,0))){ ok=0; goto done; }
  arb_poly_log_series(S0,T,n,PREC); arb_poly_add(S0,S0,u3,PREC); arb_poly_add(S0,S0,v3,PREC); arb_poly_scalar_mul_2exp_si(S0,S0,-1);
  if(!wbracket(Wv,arb_poly_get_coeff_ptr(S0,0))){ ok=0; goto done; }
  /* same linear recursion for w: f(W) = W + log W - S0, f'(W0) = 1 + 1/W0 */
  arb_poly_set_arb(W,Wv);
  { arb_t fb,t1; arb_init(fb); arb_init(t1); arb_inv(fb,Wv,PREC); arb_add_ui(fb,fb,1,PREC);
    for(slong k=1;k<n;k++){ arb_poly_log_series(T,W,k+1,PREC); arb_poly_add(T,T,W,PREC); arb_poly_sub(T,T,S0,PREC);
      arb_div(t1,arb_poly_get_coeff_ptr(T,k),fb,PREC); arb_neg(t1,t1); arb_poly_set_coeff_arb(W,k,t1); }
    arb_clear(fb); arb_clear(t1); }
  arb_poly_add(T,W,one,PREC); arb_poly_mullow(T,T,T,n,PREC); arb_poly_sub(Mb[3],Kd,T,PREC);
  for(int k=0;k<4;k++) for(slong j=0;j<n;j++){ arb_srcptr cc=arb_poly_get_coeff_ptr(Mb[k],j); if(!cc||!arb_is_finite(cc)) ok=0; }
 done:
  for(int i=0;i<23;i++) arb_poly_clear(all[i]); arb_clear(Bv); arb_clear(Wv); return ok; }

/* p(a) = sum_{k=v}^{N-1} c_k a^{k-v} + R a^{N-v} > 0 on [a0,a1]?  bisection */
static long nbox;
static int pos_box(arb_srcptr cf, slong len, double a0, double a1, int depth){
  arb_t A,s; arb_init(A); arb_init(s); arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,a0); arf_set_d(h,a1);
  arb_set_interval_arf(A,l,h,PREC); arf_clear(l); arf_clear(h);
  arb_zero(s); for(slong k=len-1;k>=0;k--){ arb_mul(s,s,A,PREC); arb_add(s,s,cf+k,PREC); }
  int ok=arb_is_positive(s); arb_clear(A); arb_clear(s);
  if(ok){ nbox++; return 1; }
  if(depth>40) return 0; double mid=0.5*(a0+a1);
  return pos_box(cf,len,a0,mid,depth+1) && pos_box(cf,len,mid,a1,depth+1); }

int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  if(argc!=5){ fprintf(stderr,"usage: %s q a1 N claim_hi\n",argv[0]); return 2; }
  Q=atoi(argv[1]); if(Q<3||Q%2==0){ fprintf(stderr,"q must be odd and >= 3\n"); return 2; } M_=(Q-1)/2;
  char *end; double a1=strtod(argv[2],&end); if(*end||!(a1>0&&a1<0.5)){ fprintf(stderr,"bad a1 (need 0<a1<0.5)\n"); return 2; }
  int N=atoi(argv[3]); if(N<6||N>40){ fprintf(stderr,"N in [6,40]\n"); return 2; }
  fmpq_t claim; fmpq_init(claim); if(fmpq_set_str(claim,argv[4],10)){ fprintf(stderr,"bad claim\n"); return 2; }
  fmpq_init(TH); fmpq_set_si(TH,M_,Q); arb_init(THb); arb_init(OMb); arb_set_fmpq(THb,TH,PREC); arb_one(OMb); arb_sub(OMb,OMb,THb,PREC);
  /* l_{n+1} = (th^{n+1} - (th-1)^{n+1})/(n+1), exact */
  LQ=malloc((KTERMS+1)*sizeof(fmpq)); LB=_arb_vec_init(KTERMS+1);
  { fmpq_t p,r,tm1; fmpq_init(p); fmpq_init(r); fmpq_init(tm1); fmpq_sub_si(tm1,TH,1);
    for(int k=0;k<=KTERMS;k++){ fmpq_init(LQ+k); fmpq_pow_si(p,TH,k+1); fmpq_pow_si(r,tm1,k+1); fmpq_sub(LQ+k,p,r);
      fmpq_div_fmpz(LQ+k,LQ+k,(fmpz[]){k+1}); arb_set_fmpq(LB+k,LQ+k,PREC); }
    fmpq_clear(p); fmpq_clear(r); fmpq_clear(tm1); }
  if(getenv("CUSP_EVAL")){ /* test mode: ball margins at a thin point; never certifies */
    arb_t A,Bv; arb_init(A); arb_init(Bv); arb_set_str(A,getenv("CUSP_EVAL"),PREC); arb_poly_t Mb[4]; for(int i=0;i<4;i++) arb_poly_init(Mb[i]);
    if(!margins_ball(Mb,A,arf_get_d(arb_midref(A),ARF_RND_NEAR),3,Bv)) { printf("eval failed\n"); return 3; }
    printf("B in "); arb_printd(Bv,25); printf("\n");
    for(int i=0;i<4;i++){ arb_printd(arb_poly_get_coeff_ptr(Mb[i],0),25); printf("\n"); } return 3; }
  const char *nm[4]={"H2(k=1): 1-u1v1","H2(k=3): 1-u3v3","H3","H4"}; int val[4]={2,2,4,4};
  /* (i) exact coefficients */
  fmpq_poly_t Mq[4]; for(int i=0;i<4;i++) fmpq_poly_init(Mq[i]);
  margins_q(Mq,N);
  int okall=1; fmpq_t c; fmpq_init(c);
  for(int i=0;i<4;i++){ for(int k=0;k<val[i];k++){ fmpq_poly_get_coeff_fmpq(c,Mq[i],k); if(!fmpq_is_zero(c)){ okall=0;
        printf("q=%d %s: coefficient a^%d is NOT zero\n",Q,nm[i],k); } }
    fmpq_poly_get_coeff_fmpq(c,Mq[i],val[i]); if(fmpq_sgn(c)<=0){ okall=0; printf("q=%d %s: leading coefficient not > 0\n",Q,nm[i]); }
    printf("q=%d %s: exact c_%d = ",Q,nm[i],val[i]); fmpq_print(c); printf(" (%.6e)",fmpq_get_d(c));
    fmpq_poly_get_coeff_fmpq(c,Mq[i],val[i]+1); printf(", c_%d = %.6e\n",val[i]+1,fmpq_get_d(c)); }
  /* (ii) remainder enclosure at the ball [0,a1] */
  arb_t A,Bv; arb_init(A); arb_init(Bv); { arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,0); arf_set_d(h,a1);
    arb_set_interval_arf(A,l,h,PREC); arf_clear(l); arf_clear(h); }
  arb_poly_t Mb[4]; for(int i=0;i<4;i++) arb_poly_init(Mb[i]);
  if(!margins_ball(Mb,A,a1/2,N+1,NULL)){ printf("q=%d FAILED: ball Taylor coefficients on [0,a1] not certified\n",Q); return 1; }
  for(int i=0;i<4&&okall;i++){
    slong len=N-val[i]+1; arb_ptr cf=_arb_vec_init(len);
    for(int k=val[i];k<N;k++){ fmpq_poly_get_coeff_fmpq(c,Mq[i],k); arb_set_fmpq(cf+(k-val[i]),c,PREC); }
    arb_set(cf+(N-val[i]),arb_poly_get_coeff_ptr(Mb[i],N));
    printf("q=%d %s: remainder coefficient R_%d in ",Q,nm[i],N); arb_printd(cf+(N-val[i]),8); printf("\n");
    nbox=0; int ok=pos_box(cf,len,0.0,a1,0);
    printf("q=%d %s: M/a^%d > 0 on [0, %.17g]: %s (%ld boxes)\n",Q,nm[i],val[i],a1,ok?"yes":"NO",nbox);
    if(!ok) okall=0; _arb_vec_clear(cf,len); }
  /* (iv) q eps(a1) = 1 - th(1-th) a1^2 B(a1) <= claim */
  arb_t a1b,e,t; arb_init(a1b); arb_init(e); arb_init(t); arb_set_d(a1b,a1);
  if(!Bbracket(Bv,a1b,a1)){ printf("q=%d FAILED: B(a1) bracket\n",Q); return 1; }
  arb_mul(e,a1b,a1b,PREC); arb_mul(e,e,Bv,PREC); arb_mul(e,e,THb,PREC); arb_mul(e,e,OMb,PREC); arb_neg(e,e); arb_add_ui(e,e,1,PREC);
  arb_set_fmpq(t,claim,PREC); arb_sub(t,t,e,PREC); int okc=arb_is_nonnegative(t);
  printf("q=%d q*eps(a1) in ",Q); arb_printd(e,15); printf("; <= %s: %s\n",argv[4],okc?"yes":"NO");
  if(!(okall&&okc)){ printf("q=%d NOT CERTIFIED\n",Q); return 1; }
  printf("q=%d CERTIFIED: (H2)-(H4) margins > 0 for all a in (0, a1], a1 = %.25g (the double nearest the input), and q*eps(a1) <= %s\n",Q,a1,argv[4]);
  printf("   (with the monotonicity of q*eps(a) and q*eps(0+) = 1 from NOTE.md: every eps with %s <= q*eps < 1 is covered)\n",argv[4]);
  return 0; }
