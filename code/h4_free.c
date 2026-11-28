/* h4_free.c -- MO 293913 (NOTE.md, Theorem 6): the margins (H4) and (H2) of Theorem 3 for EVERY theta in [3/7, 1/2],
   in particular for every q = 2m + 1 >= 7 (theta = m/q), in the range 0 < a, y = g_theta(a) <= 15 (Lemma T does y >= 15).

   Part C (cusp, 0 < a <= A1): Taylor coefficients in a of the margins at a = 0 (coefficients below the vanishing order are
     identically 0 in theta by code/cusp_symbolic.py) and a Lagrange remainder at the ball [0, A1], all with theta as a ball;
     positivity of the reduced polynomial on [0, A1] (as code/odd_cusp.c, but uniform over theta boxes).
   Part P (a priori location): for a >= A1, y <= 15 and theta in [3/7, 1/2], the point (u3, v3) (or, in mode H2_1, the
     mirrored point (v1, u1)) lies in DOM = [ULO, UHI] x [VLO, VHI] and r = (v - u)/2 >= RHO.  Boxes in (P3, theta).
   Part G (theta-free crossing test): (H4) <=> Q(u3, v3) > 0 with Q depending on (u3, v3) only; (H2, k = 3) <=> 1 - u3 v3 > 0.
     Every layout of weight theta gives a root s = v3 - v1 > 0 of phi(s) = v (1 - exp(-u expm1(s))) - s at (u, v) = (u3, v3),
     with theta = 2r / (s + u expm1(s)).  Each (u, v) box in DOM is accepted if the margin is certified > 0 or < 0 on it,
     or if phi > 0 is certified for every s whose theta(s) lies in the weight range: then no layout with such a weight
     lies in the box.  Continuity along a -> layout(a, theta) then gives the margin > 0 for all a in [A1, a(y = 15)].
   Build: cc -O2 h4_free.c -I/opt/homebrew/include -L/opt/homebrew/lib -lflint -lmpfr -lgmp -lm
   Run:   ./h4_free 0.3 20 0.002 1.15 0.9 8 0.1 CPG                    (H4)
          H4_MODE=H2_3 ./h4_free 0.3 20 0.002 1.15 0.9 8 0.1 CPG       (H2, k = 3)
          H4_MODE=H2_1 ./h4_free 0.3 20 0.00001 1.2 0.9 10 0.1 CPG     (H2, k = 1, via the mirror: weight 1 - theta in [1/2, 4/7])
   Prints CERTIFIED and exits 0 only if all three parts succeed.  H4_TLO=x sets theta_lo = x (negative control; never
   prints CERTIFIED).  Ball arithmetic: FLINT 3 / Arb, 256 bits; doubles are used only to choose boxes and guesses. */
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <flint/arb.h>
#include <flint/arb_poly.h>
#define PREC 256
#define KTERMS 160          /* kappa: Horner on l_1..l_{KTERMS+1}; tail bounded rigorously */
static double THD; static arb_t THb, OMb;   /* theta box (ball), 1-theta; THD = its midpoint (guesses only) */
static arb_ptr LB;  /* l_{n+1}, n = 0..KTERMS, as balls over the theta box */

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
  /* rho >= max(theta, 1-theta) over the theta ball, so |l_{k+1}| <= 2 rho^{k+1}/(k+1) even if the ball pokes past 1/2 */
  { arb_t a1,a2; arb_init(a1); arb_init(a2); abs_ub(a1,THb); abs_ub(a2,OMb); arb_max(rho,a1,a2,PREC); arb_clear(a1); arb_clear(a2); }
  arb_mul(t,rho,xh,PREC); int ok=0;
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
static double kd(double x){ double t=THD; return fabs(x)<1e-8 ? 1+(2*t-1)*x/2 : log((1+(1-t)*x)/(1-t*x))/x; } /* guess only */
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

static void settheta(double t0,double t1){
  arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,t0); arf_set_d(h,t1); arb_set_interval_arf(THb,l,h,PREC); arf_clear(l); arf_clear(h);
  arb_one(OMb); arb_sub(OMb,OMb,THb,PREC); THD=0.5*(t0+t1);
  arb_t p,r,tm1; arb_init(p); arb_init(r); arb_init(tm1); arb_sub_ui(tm1,THb,1,PREC);
  for(int k=0;k<=KTERMS;k++){ arb_pow_ui(p,THb,k+1,PREC); arb_pow_ui(r,tm1,k+1,PREC); arb_sub(LB+k,p,r,PREC); arb_div_ui(LB+k,LB+k,k+1,PREC); }
  arb_clear(p); arb_clear(r); arb_clear(tm1); }
static const int VAL[4]={2,2,4,4};
static int USE[4]={1,1,0,1};          /* margins certified: H2 (both), H4; H3 is not uniform in m (M2 = O(delta)) */
/* ---------------- cusp: theta box [t0,t1], a in (0, A1] ---------------- */
static double A1; static int NN; static long ncusp;
static int cusp_box(double t0,double t1,int depth){
  settheta(t0,t1); int ok=1;
  arb_t A0,AB; arb_init(A0); arb_init(AB); arb_zero(A0);
  { arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,0); arf_set_d(h,A1); arb_set_interval_arf(AB,l,h,PREC); arf_clear(l); arf_clear(h); }
  arb_poly_t Mp[4],Mb[4]; for(int i=0;i<4;i++){ arb_poly_init(Mp[i]); arb_poly_init(Mb[i]); }
  if(!margins_ball(Mp,A0,0.0,NN,NULL) || !margins_ball(Mb,AB,A1/2,NN+1,NULL)) ok=0;
  for(int i=0;i<4&&ok;i++){ if(!USE[i]) continue;
    slong len=NN-VAL[i]+1; arb_ptr cf=_arb_vec_init(len);
    /* coefficients a^0..a^{v-1} vanish identically in theta (cusp_symbolic.py); keep c_v..c_{N-1} as balls */
    for(int k=VAL[i];k<NN;k++) arb_set(cf+(k-VAL[i]),arb_poly_get_coeff_ptr(Mp[i],k));
    arb_set(cf+(NN-VAL[i]),arb_poly_get_coeff_ptr(Mb[i],NN));
    nbox=0; if(!pos_box(cf,len,0.0,A1,0)) ok=0;
    _arb_vec_clear(cf,len); }
  for(int i=0;i<4;i++){ arb_poly_clear(Mp[i]); arb_poly_clear(Mb[i]); } arb_clear(A0); arb_clear(AB);
  if(ok){ ncusp++; if(getenv("H4LOG")) printf("cusp ok theta [%.17g, %.17g]\n",t0,t1); return 1; }
  if(depth>30) { printf("cusp FAILED on theta [%.17g, %.17g]\n",t0,t1); return 0; }
  double m=0.5*(t0+t1); return cusp_box(t0,m,depth+1)&&cusp_box(m,t1,depth+1); }

/* g_t(x) = x log((1+(1-t)x)/(1-tx)) and g_t'(x), t given as (tt, 1-t = t1) balls */
static void gfun(arb_t g,arb_t gp,const arb_t tt,const arb_t t1,const arb_t x){
  arb_t n,d,l,s,s2; arb_init(n); arb_init(d); arb_init(l); arb_init(s); arb_init(s2);
  arb_mul(n,x,t1,PREC); arb_add_ui(n,n,1,PREC); arb_mul(d,x,tt,PREC); arb_neg(d,d); arb_add_ui(d,d,1,PREC);
  arb_div(l,n,d,PREC); arb_log(l,l,PREC); arb_mul(g,x,l,PREC);
  if(gp){ arb_div(s,t1,n,PREC); arb_div(s2,tt,d,PREC); arb_add(s,s,s2,PREC); arb_mul(s,s,x,PREC); arb_add(gp,l,s,PREC); }
  arb_clear(n); arb_clear(d); arb_clear(l); arb_clear(s); arb_clear(s2); }
/* certified bracket of b with g_{1-th}(b) = Y over all th in TH (ball), Y in Yb (ball): G(lo)<inf Y, G(hi)>sup Y */
static int bbr(arb_t Bv,const arb_t TH,const arb_t OM,const arb_t Yb,double guess){
  arb_t x,g,t; arb_init(x); arb_init(g); arb_init(t); int ok=0;
  double w=1e-14*(1+guess);
  for(int tr=0;tr<60&&!ok;tr++,w*=2){ double lo=guess-w, hi=guess+w; if(lo<=0) lo=0.5*guess;
    arb_set_d(x,lo); gfun(g,NULL,OM,TH,x); arb_sub(t,g,Yb,PREC); int a=arb_is_negative(t);
    arb_set_d(x,hi); arb_mul(t,x,OM,PREC); if(!(arf_cmp_si(arb_midref(t),1)<0)) { continue; }
    { arb_t one; arb_init(one); arb_one(one); int dom=arb_lt(t,one); arb_clear(one); if(!dom) continue; }
    gfun(g,NULL,OM,TH,x); arb_sub(t,g,Yb,PREC); int b=arb_is_positive(t);
    if(a&&b){ ok=1; arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi); arb_set_interval_arf(Bv,l,h,PREC); arf_clear(l); arf_clear(h); } }
  arb_clear(x); arb_clear(g); arb_clear(t); return ok; }
static double gd(double t,double x){ return x*log((1+(1-t)*x)/(1-t*x)); }
static double bguess(double th,double y){ double lo=0,hi=1/(1-th); for(int i=0;i<200;i++){ double m=0.5*(lo+hi); if(gd(1-th,m)<y) lo=m; else hi=m; } return 0.5*(lo+hi); }

/* ---------------- helpers ---------------- */
static void ival(arb_t x,double lo,double hi){ arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi);
  arb_set_interval_arf(x,l,h,PREC); arf_clear(l); arf_clear(h); }
static double lbd(const arb_t x){ arf_t t; arf_init(t); arb_get_lbound_arf(t,x,PREC); double d=arf_get_d(t,ARF_RND_FLOOR); arf_clear(t); return d; }
static double ubd(const arb_t x){ arf_t t; arf_init(t); arb_get_ubound_arf(t,x,PREC); double d=arf_get_d(t,ARF_RND_CEIL); arf_clear(t); return d; }

/* ---------------- Part P: where can a layout with a >= A1, y < 15, theta in [TLO,1/2] lie? ----------------
   Claim certified: for every such (a, theta), (u3, v3) lies in DOM = [ULO,UHI] x [VLO,VHI] and r = (v3-u3)/2 >= RHO.
   u3 = L P3, v3 = L R3, r = L theta (a + b)/2 with L = log(P1/P3)/b. */
static double ULO,UHI,VLO,VHI,RHO,TLO;
static int MODE=4, MIR=0;   /* MODE 4: margin H4 (Q); MODE 2: margin H2 (1 - uv).  MIR = 1: the mirrored point (v1, u1), weight 1 - theta */
static double PLO,PHI;     /* theta range used by the phi test (weight of the point's partner T1) */
static long npb, npt; static double seen[5]={1e9,-1e9,1e9,-1e9,1e9};
static int pbox(double p0,double p1,double t0,double t1,int depth){   /* box in (P3, theta); a = (1-P3)/theta */
  arb_t A,TH,OM,P1,P3,Y,Bv,L,u3,v3,r,t,one; arb_t *all[]={&A,&TH,&OM,&P1,&P3,&Y,&Bv,&L,&u3,&v3,&r,&t,&one};
  for(int i=0;i<13;i++) arb_init(*all[i]);
  int res=1; arb_one(one); ival(P3,p0,p1); ival(TH,t0,t1); arb_sub(OM,one,TH,PREC);
  arb_sub(A,one,P3,PREC); arb_div(A,A,TH,PREC);
  arb_mul(P1,OM,A,PREC); arb_add_ui(P1,P1,1,PREC);
  if(!arb_is_positive(P3)) goto out;
  arb_div(L,P1,P3,PREC); arb_log(L,L,PREC); arb_mul(Y,A,L,PREC);        /* y = a log(P1/P3); L holds log(P1/P3) */
  { arb_set_ui(t,15); if(arb_gt(Y,t)){ npt++; res=0; goto out; } }       /* y > 15 on the whole box: Lemma T */
  { double tg=0.5*(t0+t1), ag=(1-0.5*(p0+p1))/tg; if(!bbr(Bv,TH,OM,Y,bguess(tg,gd(tg,ag)))) goto out; }
  arb_div(L,L,Bv,PREC);
  if(!MIR){ arb_mul(u3,L,P3,PREC);
    arb_mul(v3,TH,Bv,PREC); arb_add_ui(v3,v3,1,PREC); arb_mul(v3,v3,L,PREC);
    arb_add(r,A,Bv,PREC); arb_mul(r,r,L,PREC); arb_mul(r,r,TH,PREC); arb_mul_2exp_si(r,r,-1); }
  else { /* mirrored point (v1, u1) = (L R1, L P1), r' = (u1 - v1)/2 = L (1-theta)(a+b)/2 */
    arb_mul(u3,OM,Bv,PREC); arb_sub(u3,one,u3,PREC); arb_mul(u3,u3,L,PREC);
    arb_mul(v3,L,P1,PREC);
    arb_add(r,A,Bv,PREC); arb_mul(r,r,L,PREC); arb_mul(r,r,OM,PREC); arb_mul_2exp_si(r,r,-1); }
  if(!arb_is_finite(u3)||!arb_is_finite(v3)||!arb_is_finite(r)) goto out;
  { arb_t c; arb_init(c); int ok=1;
    arb_set_d(c,ULO); ok&=arb_ge(u3,c); arb_set_d(c,UHI); ok&=arb_le(u3,c);
    arb_set_d(c,VLO); ok&=arb_ge(v3,c); arb_set_d(c,VHI); ok&=arb_le(v3,c);
    arb_set_d(c,RHO); ok&=arb_ge(r,c); arb_clear(c);
    if(ok){ npb++; double x;
      if((x=lbd(u3))<seen[0]) seen[0]=x; if((x=ubd(u3))>seen[1]) seen[1]=x;
      if((x=lbd(v3))<seen[2]) seen[2]=x; if((x=ubd(v3))>seen[3]) seen[3]=x; if((x=lbd(r))<seen[4]) seen[4]=x;
      res=0; } }
 out:
  for(int i=0;i<13;i++) arb_clear(*all[i]);
  if(res==0) return 1;
  if(depth>40){ printf("P FAILED box P3 [%.17g,%.17g] theta [%.17g,%.17g]\n",p0,p1,t0,t1); return 0; }
  if((p1-p0) >= 4*(t1-t0)){ double m=(p1>4*p0)?sqrt(p0*p1):0.5*(p0+p1); return pbox(p0,m,t0,t1,depth+1)&&pbox(m,p1,t0,t1,depth+1); }
  double m=0.5*(t0+t1); return pbox(p0,p1,t0,m,depth+1)&&pbox(p0,p1,m,t1,depth+1); }

/* ---------------- Part G: theta-free crossing test on (u, v) = (u3, v3) boxes ----------------
   Q(u,v) = log(1+u) + log(1+v) - 2 log(1+w), w + log w = c := (u + v + log(uv))/2; (H4) <=> Q > 0.
   A layout (u1,v1,u3,v3) with weight theta has s := v3 - v1 > 0 a root of
       phi(s) = v (1 - exp(-u expm1(s))) - s          (KKT: u1 = u3 e^{v3-v1}, v1 = v3 e^{u3-u1})
   and theta = 2r / D(s), D(s) = s + u expm1(s), r = (v-u)/2.
   A box is done if Q > 0 on it, or Q < 0 on it, or phi > 0 for all s with theta(s) in [TLO, 1/2]. */
static long ng[4]; static double gmin_r=1e9;
static void wpt(arb_t W,const arb_t C){ if(!wbracket(W,C)) arb_indeterminate(W); }
static int Qsign(double u0,double u1,double v0,double v1){
  arb_t U,V,C,W,Qm,Qu,Qv,t,s,e,um,vm,du,dv; arb_t *all[]={&U,&V,&C,&W,&Qm,&Qu,&Qv,&t,&s,&e,&um,&vm,&du,&dv};
  for(int i=0;i<14;i++) arb_init(*all[i]);
  int sg=0; ival(U,u0,u1); ival(V,v0,v1);
  if(MODE==2){ arb_mul(t,U,V,PREC); arb_sub_ui(t,t,1,PREC); arb_neg(t,t); sg=arb_is_positive(t)?1:(arb_is_negative(t)?-1:0); goto out; }
  /* box w enclosure (c is increasing in u and v; ball arithmetic gives an enclosure anyway) */
  arb_mul(C,U,V,PREC); arb_log(C,C,PREC); arb_add(C,C,U,PREC); arb_add(C,C,V,PREC); arb_mul_2exp_si(C,C,-1);
  wpt(W,C); if(!arb_is_finite(W)) goto out;
  /* Qu = 1/(1+u) - w(1+u)/(u(1+w)^2), Qv same with v */
  arb_add_ui(s,W,1,PREC); arb_mul(s,s,s,PREC); arb_div(s,W,s,PREC);           /* w/(1+w)^2 */
  arb_add_ui(t,U,1,PREC); arb_inv(Qu,t,PREC); arb_mul(t,t,s,PREC); arb_div(t,t,U,PREC); arb_sub(Qu,Qu,t,PREC);
  arb_add_ui(t,V,1,PREC); arb_inv(Qv,t,PREC); arb_mul(t,t,s,PREC); arb_div(t,t,V,PREC); arb_sub(Qv,Qv,t,PREC);
  /* Q at the midpoint (exact double midpoint as a point) */
  arb_set_d(um,0.5*(u0+u1)); arb_set_d(vm,0.5*(v0+v1));
  arb_mul(C,um,vm,PREC); arb_log(C,C,PREC); arb_add(C,C,um,PREC); arb_add(C,C,vm,PREC); arb_mul_2exp_si(C,C,-1);
  wpt(W,C); if(!arb_is_finite(W)) goto out;
  /* refine the point w by three interval Newton steps: N(W) = m - f(m)/f'(W), f = w + log w - c */
  for(int it=0;it<3;it++){ arb_t m,fm,fp,nw; arb_init(m); arb_init(fm); arb_init(fp); arb_init(nw);
    arb_get_mid_arb(m,W); arb_log(fm,m,PREC); arb_add(fm,fm,m,PREC); arb_sub(fm,fm,C,PREC);
    arb_inv(fp,W,PREC); arb_add_ui(fp,fp,1,PREC); arb_div(nw,fm,fp,PREC); arb_sub(nw,m,nw,PREC);
    if(arb_is_finite(nw) && arb_intersection(nw,nw,W,PREC)) arb_swap(W,nw);
    arb_clear(m); arb_clear(fm); arb_clear(fp); arb_clear(nw); }
  arb_add_ui(t,um,1,PREC); arb_add_ui(e,vm,1,PREC); arb_mul(t,t,e,PREC); arb_log(Qm,t,PREC);
  arb_add_ui(t,W,1,PREC); arb_log(t,t,PREC); arb_mul_2exp_si(t,t,1); arb_sub(Qm,Qm,t,PREC);
  arb_sub(du,U,um,PREC); arb_sub(dv,V,vm,PREC);
  arb_mul(e,Qu,du,PREC); arb_addmul(e,Qv,dv,PREC); arb_add(e,e,Qm,PREC);
  if(arb_is_positive(e)) sg=1; else if(arb_is_negative(e)) sg=-1;
 out:
  for(int i=0;i<14;i++) arb_clear(*all[i]); return sg; }
/* D(s) = s + u expm1(s) as a ball, for ball s and ball u */
static void Dfun(arb_t d,const arb_t s,const arb_t u){ arb_t t; arb_init(t); arb_expm1(t,s,PREC); arb_mul(t,t,u,PREC); arb_add(d,t,s,PREC); arb_clear(t); }
/* lower bound of phi on s in [s0,s1], u in [u0,u1], v in [v0,v1]: phi is increasing in u and v, and
   phi(s) >= v0 (1 - exp(-u0 expm1(s0))) - s1 (1 - exp(-u expm1(s)) is increasing in s). */
static int phipos(double s0,double s1,const arb_t u0,const arb_t v0,int depth){
  arb_t S,t; arb_init(S); arb_init(t); arb_set_d(S,s0);
  arb_expm1(t,S,PREC); arb_mul(t,t,u0,PREC); arb_neg(t,t); arb_exp(t,t,PREC); arb_sub_ui(t,t,1,PREC); arb_neg(t,t);
  arb_mul(t,t,v0,PREC); arb_set_d(S,s1); arb_sub(t,t,S,PREC);
  int ok=arb_is_positive(t); arb_clear(S); arb_clear(t);
  if(ok) return 1; if(depth>30) return 0; double m=0.5*(s0+s1);
  return phipos(s0,m,u0,v0,depth+1)&&phipos(m,s1,u0,v0,depth+1); }
static int phitest(double u0,double u1,double v0,double v1){
  arb_t Ul,Uh,Vl,R,Rl,Rh,T,S,D,c; arb_t *all[]={&Ul,&Uh,&Vl,&R,&Rl,&Rh,&T,&S,&D,&c}; for(int i=0;i<10;i++) arb_init(*all[i]);
  int ok=0; arb_set_d(Ul,u0); arb_set_d(Uh,u1); arb_set_d(Vl,v0);
  arb_set_d(Rl,v0); arb_sub(Rl,Rl,Uh,PREC); arb_mul_2exp_si(Rl,Rl,-1);           /* r_lo = (v0 - u1)/2 */
  arb_set_d(Rh,v1); arb_sub(Rh,Rh,Ul,PREC); arb_mul_2exp_si(Rh,Rh,-1);           /* r_hi = (v1 - u0)/2 */
  if(!arb_is_positive(Rl)) goto out;
  /* theta(s) <= PHI needs D(s; u) >= 2r/PHI, so D(s; u1) >= 2 r_lo/PHI: s >= sa where D(sa; u1) < 2 r_lo/PHI (D increasing in s, u) */
  /* theta(s) >= PLO needs D(s; u) <= 2r/PLO, so D(s; u0) <= 2 r_hi/PLO: s <= sb where D(sb; u0) > 2 r_hi/PLO */
  double sa, sb;
  { double lo=0,hi=50; arb_set_d(T,PHI); arb_div(c,Rl,T,PREC); arb_mul_2exp_si(c,c,1);
    for(int i=0;i<200;i++){ double m=0.5*(lo+hi); arb_set_d(S,m); Dfun(D,S,Uh); if(arb_lt(D,c)) lo=m; else hi=m; }
    sa=lo; arb_set_d(S,sa); Dfun(D,S,Uh); if(!arb_lt(D,c)) goto out; }
  { double lo=0,hi=50; arb_set_d(T,PLO); arb_div(c,Rh,T,PREC); arb_mul_2exp_si(c,c,1);
    for(int i=0;i<200;i++){ double m=0.5*(lo+hi); arb_set_d(S,m); Dfun(D,S,Ul); if(arb_gt(D,c)) hi=m; else lo=m; }
    sb=hi; arb_set_d(S,sb); Dfun(D,S,Ul); if(!arb_gt(D,c)) goto out; }
  if(sb<=sa){ ok=1; goto out; }
  ok=phipos(sa,sb,Ul,Vl,0);
 out: for(int i=0;i<10;i++) arb_clear(*all[i]); return ok; }
static int gbox(double u0,double u1,double v0,double v1,int depth){
  if(0.5*(v1-u0) < RHO*(1-1e-12)){ ng[3]++; return 1; }  /* r < RHO on the whole box (margin covers double rounding): excluded by Part P */
  int sg=Qsign(u0,u1,v0,v1);
  if(sg>0){ ng[0]++; return 1; } if(sg<0){ ng[1]++; return 1; }
  if(phitest(u0,u1,v0,v1)){ ng[2]++; double rr=0.5*(v0-u1); if(rr<gmin_r) gmin_r=rr; return 1; }
  if(depth>44){ printf("G FAILED box u [%.17g,%.17g] v [%.17g,%.17g]\n",u0,u1,v0,v1); return 0; }
  if((u1-u0) >= (v1-v0)){ double m=0.5*(u0+u1); return gbox(u0,m,v0,v1,depth+1)&&gbox(m,u1,v0,v1,depth+1); }
  double m=0.5*(v0+v1); return gbox(u0,u1,v0,m,depth+1)&&gbox(u0,u1,m,v1,depth+1); }

int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  if(argc!=9){ fprintf(stderr,"usage: %s A1 N ULO UHI VLO VHI RHO parts(C,P,G letters)\n",argv[0]); return 2; }
  A1=atof(argv[1]); NN=atoi(argv[2]); ULO=atof(argv[3]); UHI=atof(argv[4]); VLO=atof(argv[5]); VHI=atof(argv[6]); RHO=atof(argv[7]);
  const char *parts=argv[8];
  TLO=3.0/7.0; double THI=0.5; int negctl=0; if(getenv("H4_TLO")){ TLO=atof(getenv("H4_TLO")); negctl=1; printf("NEGATIVE-CONTROL MODE: theta_lo = %g (never CERTIFIED)\n",TLO); }
  arb_init(THb); arb_init(OMb); LB=_arb_vec_init(KTERMS+1);
  { arb_t t,q; arb_init(t); arb_init(q); arb_set_d(t,TLO); arb_set_ui(q,3); arb_div_ui(q,q,7,PREC);
    if(!negctl && !arb_lt(t,q)){ printf("TLO not below 3/7\n"); return 1; } arb_clear(t); arb_clear(q); }
  PLO=TLO; PHI=0.5;
  if(getenv("H4_MODE")&&strcmp(getenv("H4_MODE"),"H4")&&strcmp(getenv("H4_MODE"),"H2_3")&&strcmp(getenv("H4_MODE"),"H2_1")){ fprintf(stderr,"unknown H4_MODE\n"); return 2; }
  if(getenv("H4_MODE")&&!strcmp(getenv("H4_MODE"),"H2_3")){ MODE=2; }
  if(getenv("H4_MODE")&&!strcmp(getenv("H4_MODE"),"H2_1")){ MODE=2; MIR=1; PLO=0.5; PHI=nextafter(4.0/7.0,1.0); }
  if(MIR){ arb_t t,q; arb_init(t); arb_init(q); arb_set_d(t,PHI); arb_set_ui(q,4); arb_div_ui(q,q,7,PREC);
    if(!arb_gt(t,q)){ printf("PHI not above 4/7\n"); return 1; } arb_clear(t); arb_clear(q); }
  printf("margin: %s; phi-test weight range [%.17g, %.17g]\n", MODE==4?"H4 (Q)":(MIR?"H2 k=1 via the mirrored point (v1,u1)":"H2 k=3 (1 - u3 v3)"),PLO,PHI);
  time_t w0=time(NULL); int ok=1;
  printf("h4_free: A1 = %.17g, N = %d, DOM = [%.17g,%.17g] x [%.17g,%.17g], RHO = %.17g, theta in [%.17g, 1/2]\n",A1,NN,ULO,UHI,VLO,VHI,RHO,TLO);
  if(strchr(parts,'C')){
    int nt=64; for(int i=0;i<nt&&ok;i++) ok=cusp_box(TLO+(THI-TLO)*i/nt, i==nt-1?THI:TLO+(THI-TLO)*(i+1)/nt,0);
    printf("Part C (cusp, 0 < a <= A1; margins H2 k=1,3 and H4): theta boxes %ld, %s, %.0fs\n",ncusp,ok?"ok":"FAILED",(double)(time(NULL)-w0));
    if(!ok){ printf("NOT CERTIFIED\n"); return 1; } }
  if(strchr(parts,'P')){
    /* P3 = 1 - theta a from a cut PC (y > 15 certified at P3 = PC, hence for all P3 <= PC: y decreases in P3) up to 1 - t0 A1 */
    int nt=256; double PC=1e-7;
    for(int i=0;i<nt&&ok;i++){ double t0=TLO+(THI-TLO)*i/nt, t1=(i==nt-1)?THI:TLO+(THI-TLO)*(i+1)/nt;
      { arb_t A,TH,OM,P1,P3,Y,c; arb_init(A); arb_init(TH); arb_init(OM); arb_init(P1); arb_init(P3); arb_init(Y); arb_init(c);
        arb_set_d(P3,PC); ival(TH,t0,t1); arb_one(OM); arb_sub(OM,OM,TH,PREC); arb_one(A); arb_sub(A,A,P3,PREC); arb_div(A,A,TH,PREC);
        arb_mul(P1,OM,A,PREC); arb_add_ui(P1,P1,1,PREC);
        arb_div(Y,P1,P3,PREC); arb_log(Y,Y,PREC); arb_mul(Y,Y,A,PREC); arb_set_ui(c,15);
        if(!arb_gt(Y,c)){ printf("P: y > 15 at P3 = PC not certified on theta [%g,%g]\n",t0,t1); ok=0; }
        arb_clear(A); arb_clear(TH); arb_clear(OM); arb_clear(P1); arb_clear(P3); arb_clear(Y); arb_clear(c); }
      if(ok) ok=pbox(PC,nextafter(nextafter(1-t0*A1*(1-1e-9),2.0),2.0),t0,t1,0); }   /* padded up: covers every a >= A1 despite rounding (referee fix) */
    printf("Part P (a >= A1, y <= 15 => %s in DOM, r >= RHO): boxes %ld (+%ld tail), %s, %.0fs; hull of enclosures: first coord in [%.6g,%.6g], second in [%.6g,%.6g], r >= %.6g\n", MIR?"(v1,u1)":"(u3,v3)",
      npb,npt,ok?"ok":"FAILED",(double)(time(NULL)-w0),seen[0],seen[1],seen[2],seen[3],seen[4]);
    if(!ok){ printf("NOT CERTIFIED\n"); return 1; } }
  if(strchr(parts,'G')){
    int G=64;
    for(int i=0;i<G&&ok;i++){ double u0=ULO+(UHI-ULO)*i/G, u1=(i==G-1)?UHI:ULO+(UHI-ULO)*(i+1)/G;
      for(int j=0;j<G&&ok;j++){ double v0=VLO+(VHI-VLO)*j/G, v1=(j==G-1)?VHI:VLO+(VHI-VLO)*(j+1)/G; ok=gbox(u0,u1,v0,v1,0); }
      if(getenv("H4LOG")) printf("  G u up to %.6f: M>0 %ld, M<0 %ld, phi %ld, corner %ld, %.0fs\n",u1,ng[0],ng[1],ng[2],ng[3],(double)(time(NULL)-w0)); }
    printf("Part G (crossing test on DOM): M>0 %ld, M<0 %ld, phi %ld, corner %ld boxes; min r of phi boxes %.6g; %s, %.0fs\n",ng[0],ng[1],ng[2],ng[3],gmin_r,ok?"ok":"FAILED",(double)(time(NULL)-w0));
    if(!ok){ printf("NOT CERTIFIED\n"); return 1; } }
  if(!negctl && strcmp(parts,"CPG")==0){ printf("CERTIFIED\n"); return 0; }
  printf("(partial run: parts %s ok; not a full certificate)\n",parts); return 3; }
