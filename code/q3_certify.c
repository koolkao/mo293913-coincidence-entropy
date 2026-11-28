/* q3_certify.c (MO 293913, q = 3; NOTE.md, Theorem 4). Rigorous FLINT/Arb certificate of statement (C): for every
   lambda in [lam_lo, lam_hi] (lam_lo > 3), every global maximiser of
       Phi_lam(p) = H(p) + log sum_i exp(-lam p_i)      (p in the 2-simplex)
   is, up to permutation, p_A(t) = (1-2t, t, t) with t in a closed interval I_A ⊂ [0,1/3) or t in I_B ⊂ (1/3,1/2], and
   psi_lam(t) = Phi_lam(p_A(t)) is strictly concave on I_A and on I_B.  (That the maximisers are then exactly one point in
   I_A and its Gibbs image in I_B is Lemma 4.3 of the note, not something this program checks.)

   Chamber p1 >= p2 >= p3, A-chart: p = (1-2t, t+s, t-s), 0 <= s <= min(t, 1-3t).  B-chart (fixed p3):
   p = (tau+sig, tau-sig, 1-2tau), tau = (1-t+s)/2, sig = (1-3t-s)/2 >= 0 (bounds rounded outward in Arb).
   Tests on a box (all with lam in the ball LAM = [l0, l1]):
    FAR   : Phi_lam(p) < Phi_lam(p_ref) for all p in box, lam in LAM (p_ref a fixed point on the line):
            naive enclosure, or mean-value form of D = Phi_lam(p) - Phi_lam(p_ref) in (lam, t, s).
    FIBER : (exact identity) Phi(t,s) - Phi(t,0) = -t K(s/t) + log(1 + w (cosh(lam s) - 1)),
            K(u) = sum_k u^{2k}/(k(2k-1)), w = 2/(2 + exp(-lam(1-3t))).  With log(1+x) <= x, for 0 < s <= s1 <= t:
            Phi(t,s) - Phi(t,0) <= -G1 s^2 - G2 s^4,  G1 = C_1,  G2 = C_2 - sum_{3<=k<=KM} max(0,-C_k) s1^{2k-4} - T(s1)/s1^4,
            C_k = t^{1-2k}/(k(2k-1)) - w lam^{2k}/(2k)!,  T(s) = sum_{k>KM} w (lam s)^{2k}/(2k)! (geometric tail bound).
            Accept if G1 > 0 and G1 + G2 s1^2 > 0 (every box point off the line is below its line point).
    STRIP : Phi(t,s) <= psi(t) + B, B = sup_{x in [s0^2,s1^2]} (-G1 x - G2 x^2); accept if psi(t) + B < Phi(p_ref).
    STRIPC: the same B against the line maximum: psi(t_A) - psi(t) >= (kappa/2) dist(t,[TS0,TS1])^2 on I_A (or I_B).
            The same three tests in the B-chart (identical formula with t -> tau, s -> sig).
   Line (1-D, t in [0,1/2]): FAR outside I_A u I_B, psi'' < 0 on I_A, I_B.
   build: cc -O2 q3_certify.c -lflint -lmpfr -lgmp -lm      usage: ./q3_certify lam_lo lam_hi [h0] [budget]
   Prints CERTIFIED and exits 0 only if every slab and both end enclosures of q*eps are certified. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#include <flint/arb.h>
#define PREC 128
#define KM 8
typedef long double LD;
static void iv(arb_t x,double lo,double hi){ arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi);
  arb_set_interval_arf(x,l,h,PREC); arf_clear(l); arf_clear(h); }
/* clip a ball to [0, inf): returns 0 if certainly negative */
static int clip0(arb_t x){ arf_t l,h; arf_init(l); arf_init(h); arb_get_lbound_arf(l,x,PREC); arb_get_ubound_arf(h,x,PREC);
  int ok=1; if(arf_sgn(h)<0) ok=0; else if(arf_sgn(l)<0){ arf_zero(l); arb_set_interval_arf(x,l,h,PREC); }
  arf_clear(l); arf_clear(h); return ok; }
/* phi(t) = -t log t at an exact arf point t >= 0 */
static void phi_pt(arb_t r,const arf_t t){ if(arf_is_zero(t)){ arb_zero(r); return; } arb_t x; arb_init(x); arb_set_arf(x,t);
  arb_log(r,x,PREC); arb_mul(r,r,x,PREC); arb_neg(r,r); arb_clear(x); }
/* tight enclosure of phi over x (x subset [0, inf)): phi concave, max 1/e at 1/e */
static void phi_iv(arb_t r,const arb_t x){
  arf_t l,h; arf_init(l); arf_init(h); arb_get_lbound_arf(l,x,PREC); arb_get_ubound_arf(h,x,PREC);
  if(arf_sgn(l)<0) arf_zero(l);
  arb_t a,b,ie; arb_init(a); arb_init(b); arb_init(ie); phi_pt(a,l); phi_pt(b,h);
  arf_t lo,hi,t; arf_init(lo); arf_init(hi); arf_init(t);
  arb_get_lbound_arf(lo,a,PREC); arb_get_lbound_arf(t,b,PREC); if(arf_cmp(t,lo)<0) arf_set(lo,t);
  arb_get_ubound_arf(hi,a,PREC); arb_get_ubound_arf(t,b,PREC); if(arf_cmp(t,hi)>0) arf_set(hi,t);
  arb_const_e(ie,PREC); arb_inv(ie,ie,PREC); /* 1/e */
  arf_t el,eh; arf_init(el); arf_init(eh); arb_get_lbound_arf(el,ie,PREC); arb_get_ubound_arf(eh,ie,PREC);
  if(arf_cmp(l,eh)<=0 && arf_cmp(h,el)>=0){ if(arf_cmp(eh,hi)>0) arf_set(hi,eh); }
  arb_set_interval_arf(r,lo,hi,PREC);
  arf_clear(l); arf_clear(h); arf_clear(lo); arf_clear(hi); arf_clear(t); arf_clear(el); arf_clear(eh);
  arb_clear(a); arb_clear(b); arb_clear(ie); }
/* Gibbs weights and log Z for p (balls), lam (ball) */
static void gibbs(arb_t w[3],arb_t lz,const arb_t lam,arb_t p[3]){
  arb_t e[3],z; arb_init(z); for(int i=0;i<3;i++){ arb_init(e[i]); arb_mul(e[i],lam,p[i],PREC); arb_neg(e[i],e[i]); arb_exp(e[i],e[i],PREC); }
  arb_add(z,e[0],e[1],PREC); arb_add(z,z,e[2],PREC); if(lz) arb_log(lz,z,PREC);
  if(w) for(int i=0;i<3;i++) arb_div(w[i],e[i],z,PREC);
  for(int i=0;i<3;i++) arb_clear(e[i]); arb_clear(z); }
/* naive enclosure of Phi over (lam ball, p balls) */
static void Phi_naive(arb_t r,const arb_t lam,arb_t p[3]){
  arb_t f,lz; arb_init(f); arb_init(lz); arb_zero(r);
  for(int i=0;i<3;i++){ phi_iv(f,p[i]); arb_add(r,r,f,PREC); }
  gibbs(NULL,lz,lam,p); arb_add(r,r,lz,PREC); arb_clear(f); arb_clear(lz); }
/* p from A-chart (t,s) balls; returns 0 if certainly outside the simplex */
static int pA(arb_t p[3],const arb_t t,const arb_t s){
  arb_mul_2exp_si(p[0],t,1); arb_neg(p[0],p[0]); arb_add_ui(p[0],p[0],1,PREC);
  arb_add(p[1],t,s,PREC); arb_sub(p[2],t,s,PREC);
  return clip0(p[0])&&clip0(p[1])&&clip0(p[2]); }
static int allpos(arb_t p[3]){ return arb_is_positive(p[0])&&arb_is_positive(p[1])&&arb_is_positive(p[2]); }
/* gradient pieces at (lam,p): g_i = -log p_i - lam w_i (the -1 cancels in directions summing to 0), and <p,w> */
static void grads(arb_t g[3],arb_t pw,const arb_t lam,arb_t p[3]){
  arb_t w[3],t; arb_init(t); for(int i=0;i<3;i++) arb_init(w[i]); gibbs(w,NULL,lam,p); arb_zero(pw);
  for(int i=0;i<3;i++){ arb_log(g[i],p[i],PREC); arb_mul(t,lam,w[i],PREC); arb_add(g[i],g[i],t,PREC); arb_neg(g[i],g[i]);
    arb_addmul(pw,p[i],w[i],PREC); }
  for(int i=0;i<3;i++) arb_clear(w[i]); arb_clear(t); }

/* globals for the current lambda slab */
static double L0,L1,LM; static arb_t LAM,LAMM;   /* LAM=[L0,L1], LAMM = point LM */
static double TREF; static arb_t PREFv;          /* Phi_LAM(p_ref) enclosure, and at LM */
static arb_t PREFm, PWREF;                       /* Phi_LM(p_ref), <p_ref,w> over LAM */
static double IA0,IA1,IB0,IB1;                    /* line intervals */
static long cnt[8]; static double LFRAC;
static void setref(void){
  arb_t p[3],t,s,g[3]; for(int i=0;i<3;i++){ arb_init(p[i]); arb_init(g[i]); } arb_init(t); arb_init(s);
  arb_set_d(t,TREF); arb_zero(s); pA(p,t,s);
  Phi_naive(PREFv,LAM,p); Phi_naive(PREFm,LAMM,p); grads(g,PWREF,LAM,p);
  for(int i=0;i<3;i++){ arb_clear(p[i]); arb_clear(g[i]); } arb_clear(t); arb_clear(s); }
/* FAR test on A-chart box (or a line box with s=[0,0]); returns 1 if Phi < Phi(p_ref) on box x LAM.
   extra: an additional upper bound to add (STRIP), may be NULL */
static int far_ts(double t0,double t1,double s0,double s1,const arb_t extra){
  int ok=0; arb_t T,S,p[3],v,d; arb_init(T); arb_init(S); arb_init(v); arb_init(d); for(int i=0;i<3;i++) arb_init(p[i]);
  iv(T,t0,t1); iv(S,s0,s1);
  if(!pA(p,T,S)){ ok=1; goto out; }        /* entirely outside the simplex: nothing to prove */
  Phi_naive(v,LAM,p); if(extra) arb_add(v,v,extra,PREC); arb_sub(d,v,PREFv,PREC);
  if(arb_is_negative(d)){ ok=1; cnt[0]++; goto out; }
  if(allpos(p)){ /* mean-value form */
    arb_t g[3],pw,tm,sm,pm[3],dt,ds,dl,u,x0,x1; for(int i=0;i<3;i++){ arb_init(g[i]); arb_init(pm[i]); }
    arb_init(pw); arb_init(tm); arb_init(sm); arb_init(dt); arb_init(ds); arb_init(dl); arb_init(u); arb_init(x0); arb_init(x1);
    double tmd=0.5*(t0+t1), smd=0.5*(s0+s1);
    grads(g,pw,LAM,p);
    /* d/dt = -2 g0 + g1 + g2 ; d/ds = g1 - g2 ; d/dlam = -<p,w> */
    arb_set_d(tm,tmd); arb_set_d(sm,smd);
    if(pA(pm,tm,sm) && allpos(pm)){
      Phi_naive(u,LAMM,pm); arb_sub(u,u,PREFm,PREC);            /* D(LM, mid) */
      arb_mul_2exp_si(dt,g[0],1); arb_neg(dt,dt); arb_add(dt,dt,g[1],PREC); arb_add(dt,dt,g[2],PREC);
      arb_sub(ds,g[1],g[2],PREC);
      arb_sub(dl,PWREF,pw,PREC);                                 /* dD/dlam = <p_ref,w> - <p,w> */
      arb_set_d(x0,t0); arb_set_d(x1,t1); arb_sub(x0,x0,tm,PREC); arb_sub(x1,x1,tm,PREC); arb_union(x0,x0,x1,PREC); arb_addmul(u,dt,x0,PREC);
      arb_set_d(x0,s0); arb_set_d(x1,s1); arb_sub(x0,x0,sm,PREC); arb_sub(x1,x1,sm,PREC); arb_union(x0,x0,x1,PREC); arb_addmul(u,ds,x0,PREC);
      arb_set_d(x0,L0); arb_set_d(x1,L1); arb_sub(x0,x0,LAMM,PREC); arb_sub(x1,x1,LAMM,PREC); arb_union(x0,x0,x1,PREC);
      { arb_t lt; arb_init(lt); arb_mul(lt,dl,x0,PREC); arb_add(u,u,lt,PREC);
        double rl=mag_get_d(arb_radref(lt)), ru=mag_get_d(arb_radref(u)); LFRAC= ru>0? rl/ru : 0; arb_clear(lt); }
      if(extra) arb_add(u,u,extra,PREC);
      if(arb_is_negative(u)){ ok=1; cnt[1]++; } }
    for(int i=0;i<3;i++){ arb_clear(g[i]); arb_clear(pm[i]); }
    arb_clear(pw); arb_clear(tm); arb_clear(sm); arb_clear(dt); arb_clear(ds); arb_clear(dl); arb_clear(u); arb_clear(x0); arb_clear(x1); }
 out:
  arb_clear(T); arb_clear(S); arb_clear(v); arb_clear(d); for(int i=0;i<3;i++) arb_clear(p[i]); return ok; }
/* FIBER bound on t in [t0,t1] (t0>0), s in [s0, s1], 0 <= s0 < s1 <= t0.
   E(t,s) := Phi(t,s) - Phi(t,0) <= -G1 s^2 - G2 s^4 with G1 = C_1, G2 = C_2 - sum_{3<=k<=KM} max(0,-C_k) s1^{2k-4}
   - T(s1)/s1^4 (lower bounds over the box and LAM).  Returns 1 if E < 0 for every s in (0, s1] (G1 > 0 and
   G1 + G2 s1^2 > 0).  Otherwise sets bound = an upper bound of max_{s in [s0,s1]} (-G1 s^2 - G2 s^4), or +inf. */
static int fiber(double t0,double t1,double s0,double s1,arb_t bound){
  arb_t T,w,C,tk,lk,fac,neg,S1,y,tail,x,s2,G1,G2; arb_init(T); arb_init(w); arb_init(C); arb_init(tk); arb_init(lk); arb_init(fac);
  arb_init(neg); arb_init(S1); arb_init(y); arb_init(tail); arb_init(x); arb_init(s2); arb_init(G1); arb_init(G2);
  iv(T,t0,t1); arb_set_d(S1,s1); arb_mul(s2,S1,S1,PREC); int ok=0; if(bound) arb_pos_inf(bound);
  arb_mul_ui(x,T,3,PREC); arb_sub_ui(x,x,1,PREC); arb_mul(x,x,LAM,PREC); arb_exp(x,x,PREC); arb_add_ui(x,x,2,PREC); arb_ui_div(w,2,x,PREC);
  arb_zero(neg);
  for(int k=1;k<=KM;k++){
    arb_pow_ui(tk,T,2*k-1,PREC); arb_mul_ui(tk,tk,k*(2*k-1),PREC); arb_inv(tk,tk,PREC);       /* t^{1-2k}/(k(2k-1)) */
    arb_pow_ui(lk,LAM,2*k,PREC); arb_fac_ui(fac,2*k,PREC); arb_div(lk,lk,fac,PREC); arb_mul(lk,lk,w,PREC);
    arb_sub(C,tk,lk,PREC);
    if(!arb_is_finite(C)){ arb_zero(G1); arb_zero(G2); goto fibfail; }
    if(k==1) arb_set(G1,C); else if(k==2) arb_set(G2,C);
    else { arf_t lb; arf_init(lb); arb_get_lbound_arf(lb,C,PREC);
      if(arf_sgn(lb)<0){ arb_t c2; arb_init(c2); arb_set_arf(c2,lb); arb_neg(c2,c2); arb_pow_ui(y,s2,k-2,PREC); arb_mul(c2,c2,y,PREC); arb_add(neg,neg,c2,PREC); arb_clear(c2);} arf_clear(lb); } }
  arb_mul(x,LAM,S1,PREC); arb_mul(x,x,x,PREC); arb_div_ui(y,x,(2*KM+3)*(2*KM+4),PREC); arb_sub_ui(y,y,1,PREC); arb_neg(y,y);
  if(arb_is_positive(y)&&arb_is_finite(neg)){
    /* tail/s1^4 <= w lam^{2KM+2} s1^{2KM-2}/(2KM+2)!/(1-(lam s1)^2/((2KM+3)(2KM+4))) */
    arb_pow_ui(tail,LAM,2*KM+2,PREC); arb_pow_ui(x,S1,2*KM-2,PREC); arb_mul(tail,tail,x,PREC); arb_fac_ui(fac,2*KM+2,PREC);
    arb_div(tail,tail,fac,PREC); arb_mul(tail,tail,w,PREC); arb_div(tail,tail,y,PREC);
    arb_sub(G2,G2,neg,PREC); arb_sub(G2,G2,tail,PREC);
    arb_mul(x,G2,s2,PREC); arb_add(x,x,G1,PREC);
    if(arb_is_positive(G1)&&arb_is_positive(x)) ok=1;
    else if(bound){
      arf_t g1,g2; arf_init(g1); arf_init(g2); arb_get_lbound_arf(g1,G1,PREC); arb_get_lbound_arf(g2,G2,PREC);
      arb_t a1,a2,X0,X1,v; arb_init(a1); arb_init(a2); arb_init(X0); arb_init(X1); arb_init(v);
      arb_set_arf(a1,g1); arb_set_arf(a2,g2); arb_set_d(X0,s0); arb_mul(X0,X0,X0,PREC); arb_set(X1,s2);
      /* h(x) = -a1 x - a2 x^2 on [X0,X1]; enclose max: if a2 > 0, h concave, vertex x* = -a1/(2a2) */
      arb_t X; arb_init(X); arb_union(X,X0,X1,PREC);
      if(arf_sgn(g2)>0){ arb_t xs; arb_init(xs); arb_div(xs,a1,a2,PREC); arb_mul_2exp_si(xs,xs,-1); arb_neg(xs,xs);
        /* clip vertex into [X0,X1] */
        if(arb_lt(xs,X0)) arb_set(xs,X0); else if(arb_gt(xs,X1)) arb_set(xs,X1); else if(!arb_contains(X,xs)) arb_set(xs,X);
        arb_mul(v,a2,xs,PREC); arb_add(v,v,a1,PREC); arb_mul(v,v,xs,PREC); arb_neg(v,v); arb_clear(xs); }
      else { arb_mul(v,a2,X,PREC); arb_add(v,v,a1,PREC); arb_mul(v,v,X,PREC); arb_neg(v,v); }   /* naive enclosure */
      arf_t ub; arf_init(ub); arb_get_ubound_arf(ub,v,PREC); if(arf_sgn(ub)<0) arf_zero(ub); arb_set_arf(bound,ub); arf_clear(ub);
      arf_clear(g1); arf_clear(g2); arb_clear(a1); arb_clear(a2); arb_clear(X0); arb_clear(X1); arb_clear(v); arb_clear(X); } }
fibfail:
  arb_clear(s2); arb_clear(T); arb_clear(w); arb_clear(C); arb_clear(tk); arb_clear(lk); arb_clear(fac); arb_clear(neg);
  arb_clear(S1); arb_clear(y); arb_clear(tail); arb_clear(x); arb_clear(G1); arb_clear(G2); return ok; }
/* STRIPC: line box [t0,t1] inside I (concave, |psi''| >= KAP), the line maximiser t*(lam) in (TS0,TS1) for all lam;
   then psi(t) <= psi(t*) - KAP/2 dist(t,[TS0,TS1])^2; accept if that beats bound. */
static double KAPA,KAPB,TSA0,TSA1,TSB0,TSB1;
static int stripc(double t0,double t1,double kap,double ts0,double ts1,double I0,double I1,const arb_t bound){
  if(!(kap>0)||!(t0>=I0&&t1<=I1)) return 0; arb_t x,y; arb_init(x); arb_init(y);
  if(t0>=ts1){ arb_set_d(x,t0); arb_set_d(y,ts1); } else if(t1<=ts0){ arb_set_d(x,ts0); arb_set_d(y,t1); } else { arb_clear(x); arb_clear(y); return 0; }
  arb_sub(x,x,y,PREC); arb_clear(y); arb_mul(x,x,x,PREC);   /* exact distance^2 */ { arb_t kk; arb_init(kk); arb_set_d(kk,kap); arb_mul_2exp_si(kk,kk,-1); arb_mul(x,x,kk,PREC); arb_clear(kk); } /* kap, d exact doubles; product in arb */
  arb_sub(x,x,bound,PREC); int ok=arb_is_positive(x); arb_clear(x); return ok; }
/* (1 + c*t + s)/2 computed exactly in Arb, rounded to a double downward (dir<0) or upward (dir>0) */
static double bchart(int one,int c,double s,double t,int dir){ arb_t x,y; arb_init(x); arb_init(y);
  arb_set_d(x,t); arb_mul_si(x,x,c,PREC); arb_add_si(x,x,one,PREC); arb_set_d(y,s); arb_add(x,x,y,PREC); arb_mul_2exp_si(x,x,-1);
  arf_t b; arf_init(b); if(dir<0) arb_get_lbound_arf(b,x,PREC); else arb_get_ubound_arf(b,x,PREC);
  double r=arf_get_d(b,dir<0?ARF_RND_FLOOR:ARF_RND_CEIL); arf_clear(b); arb_clear(x); arb_clear(y); return r; }
/* 2-D certification of the chamber for the current slab. returns 1 on success */
static long BUDGET=400000;
static LD dpsi(LD t,LD l); static LD ddpsi(LD t,LD l);
static LD SLA0,SLA1,SLT0,SLT1;  /* slab ends and the numerical t* there */
static LD tnewton(LD l){ LD t=SLT0+(SLT1-SLT0)*(l-SLA0)/(SLA1-SLA0); for(int i=0;i<30;i++){ LD d=dpsi(t,l)/ddpsi(t,l); LD tn=t-d; if(tn<=0) tn=t/2; if(tn>=1.0L/3) tn=(t+1.0L/3)/2; t=tn; if(fabsl(d)<1e-19L*t) break; } return t; }
static void setlam(double l0,double l1){ L0=l0; L1=l1; LM=0.5*(l0+l1); iv(LAM,l0,l1); arb_set_d(LAMM,LM); TREF=(double)tnewton(LM); setref(); }
static int cert2d(long *nb){
  int cap=1<<21; static double *q0=NULL,*q1,*r0,*r1,*la,*lb; static int *dep,*dl; if(!q0){ q0=malloc(cap*8); q1=malloc(cap*8); r0=malloc(cap*8); r1=malloc(cap*8); la=malloc(cap*8); lb=malloc(cap*8); dep=malloc(cap*4); dl=malloc(cap*4);
    if(!q0||!q1||!r0||!r1||!la||!lb||!dep||!dl){ fprintf(stderr,"oom\n"); exit(2);} }
  double SL0=L0, SL1=L1;
  int top=0; q0[0]=0; q1[0]=0.375; r0[0]=0; r1[0]=0.25; la[0]=SL0; lb[0]=SL1; dep[0]=0; dl[0]=0; top=1; long n=0;
  arb_t x,bd; arb_init(x); arb_init(bd); int ok=1;
  while(top>0){ top--; double t0=q0[top],t1=q1[top],s0=r0[top],s1=r1[top],l0=la[top],l1=lb[top]; int d=dep[top], e=dl[top]; n++;
    if(n>BUDGET){ ok=0; break; }
    if(l0!=L0||l1!=L1) setlam(l0,l1);
    /* outside chamber: s0 > t1 or s0 > 1-3 t0 (exact dyadic arithmetic) */
    arb_set_d(x,s0); arb_sub(x,x,(arb_set_d(bd,t1),bd),PREC); if(arb_is_positive(x)) continue;
    arb_set_d(x,t0); arb_mul_ui(x,x,3,PREC); arb_sub_ui(x,x,1,PREC); arb_add(x,x,(arb_set_d(bd,s0),bd),PREC); if(arb_is_positive(x)) continue;
    LFRAC=0;
    if(far_ts(t0,t1,s0,s1,NULL)) continue;
    double lf=LFRAC;
    /* A strip */
    if(t0>0 && s1<=t0){ if(fiber(t0,t1,s0,s1,bd)){ cnt[2]++; continue; }
      if(arb_is_finite(bd)){ if(stripc(t0,t1,KAPA,TSA0,TSA1,IA0,IA1,bd)){ cnt[6]++; continue; }
        if(far_ts(t0,t1,0,0,bd)){ cnt[3]++; continue; } } }
    /* B strip: tau in [(1-t1+s0)/2,(1-t0+s1)/2], sig in [max(0,(1-3t1-s1)/2),(1-3t0-s0)/2] */
    { double ta0=bchart(1,-1,s0,t1,-1), ta1=bchart(1,-1,s1,t0,+1), sg1=bchart(1,-3,-s0,t0,+1), sg0=bchart(1,-3,-s1,t1,-1);
      if(sg0<0) sg0=0;
      if(sg1<=0){ cnt[4]++; continue; }   /* sig <= 0 on the box: its chamber points lie on the B-line (handled by the line test) */
      if(sg1>0 && sg1<=ta0){ if(fiber(ta0,ta1,sg0,sg1,bd)){ cnt[4]++; continue; }
        if(arb_is_finite(bd)){ if(stripc(ta0,ta1,KAPB,TSB0,TSB1,IB0,IB1,bd)){ cnt[7]++; continue; }
          if(far_ts(ta0,ta1,0,0,bd)){ cnt[5]++; continue; } } } }
    if(d>=70||e>=40||top+2>=cap){ ok=0; break; }
    double tm=0.5*(t0+t1), sm=0.5*(s0+s1), lm=0.5*(l0+l1);
    #define PUSH(A,B,C,D_,E,F,G,H) { q0[top]=A; q1[top]=B; r0[top]=C; r1[top]=D_; la[top]=E; lb[top]=F; dep[top]=G; dl[top]=H; top++; }
    if(lf>0.5 && lm>l0 && lm<l1){ PUSH(t0,t1,s0,s1,l0,lm,d,e+1); PUSH(t0,t1,s0,s1,lm,l1,d,e+1); }
    else if((t1-t0)>=(s1-s0)){ PUSH(t0,tm,s0,s1,l0,l1,d+1,e); PUSH(tm,t1,s0,s1,l0,l1,d+1,e); }
    else { PUSH(t0,t1,s0,sm,l0,l1,d+1,e); PUSH(t0,t1,sm,s1,l0,l1,d+1,e); } }
  setlam(SL0,SL1);
  arb_clear(x); arb_clear(bd); *nb=n; return ok; }
/* psi'' on line box [t0,t1] with LAM: -4/p1 - 2/t + lam^2(4w1 + 2w2 - 4(w2-w1)^2) < 0 */
static double CMAX; /* running max of upper(psi'') */
static int concave(double t0,double t1){
  arb_t T,S,p[3],w[3],h,x,y; arb_init(T); arb_init(S); arb_init(h); arb_init(x); arb_init(y); for(int i=0;i<3;i++){ arb_init(p[i]); arb_init(w[i]); }
  iv(T,t0,t1); arb_zero(S); int ok=0;
  if(pA(p,T,S)){ gibbs(w,NULL,LAM,p);
    /* -4/p1 - 2/t <= -4/ub(p1) - 2/ub(t)  (valid also when p1 or t reaches 0) */
    { arf_t u; arf_init(u); arb_t v; arb_init(v);
      arb_get_ubound_arf(u,p[0],PREC); arb_set_arf(v,u); arb_ui_div(h,4,v,PREC);
      arb_get_ubound_arf(u,p[1],PREC); arb_set_arf(v,u); arb_ui_div(x,2,v,PREC); arb_add(h,h,x,PREC); arb_neg(h,h);
      arf_clear(u); arb_clear(v); }
    arb_mul_ui(x,w[0],4,PREC); arb_addmul_ui(x,w[1],2,PREC); arb_sub(y,w[1],w[0],PREC); arb_mul(y,y,y,PREC); arb_mul_ui(y,y,4,PREC); arb_sub(x,x,y,PREC);
    arb_mul(y,LAM,LAM,PREC); arb_addmul(h,x,y,PREC); ok=arb_is_negative(h);
    if(ok){ arf_t u; arf_init(u); arb_get_ubound_arf(u,h,PREC); double ud=arf_get_d(u,ARF_RND_CEIL);   /* u < 0: round toward +inf (v0.7.1 fix) */ if(ud>CMAX) CMAX=ud; arf_clear(u);} }
  arb_clear(T); arb_clear(S); arb_clear(h); arb_clear(x); arb_clear(y); for(int i=0;i<3;i++){ arb_clear(p[i]); arb_clear(w[i]); } return ok; }
static int cert_conc(double a,double b,int d){ if(concave(a,b)) return 1; if(d>40) return 0; double m=0.5*(a+b); return cert_conc(a,m,d+1)&&cert_conc(m,b,d+1); }
static int cert_line(double a,double b,int d){ /* far on [a,b] minus I_A, I_B */
  if(b<=a) return 1;
  if(a>=IA0&&b<=IA1) return 1; if(a>=IB0&&b<=IB1) return 1;
  if(!(b<IA0||a>IA1||b<IB0||a>IB1) && 0){}
  if(far_ts(a,b,0,0,NULL)) return 1; if(d>60) return 0; double m=0.5*(a+b);
  /* split at interval ends when straddling */
  double cuts[4]={IA0,IA1,IB0,IB1}; for(int i=0;i<4;i++) if(a<cuts[i]&&cuts[i]<b){ m=cuts[i]; break; }
  return cert_line(a,m,d+1)&&cert_line(m,b,d+1); }
/* sign of psi'(t) for all lam in LAM: +1, -1, or 0 (unknown) */
static int dsign(double t){ arb_t T,S,p[3],g[3],pw,dt; arb_init(T); arb_init(S); arb_init(pw); arb_init(dt); for(int i=0;i<3;i++){ arb_init(p[i]); arb_init(g[i]); }
  arb_set_d(T,t); arb_zero(S); int r=0; if(pA(p,T,S)&&allpos(p)){ grads(g,pw,LAM,p);
    arb_mul_2exp_si(dt,g[0],1); arb_neg(dt,dt); arb_add(dt,dt,g[1],PREC); arb_add(dt,dt,g[2],PREC);
    r=arb_is_positive(dt)?1:(arb_is_negative(dt)?-1:0); }
  arb_clear(T); arb_clear(S); arb_clear(pw); arb_clear(dt); for(int i=0;i<3;i++){ arb_clear(p[i]); arb_clear(g[i]); } return r; }
static int tsbound(LD a,LD b,double I0,double I1,double *o0,double *o1){
  LD lo=fminl(a,b), hi=fmaxl(a,b), d=fmaxl(hi-lo,1e-16L*hi);
  *o0=I0; *o1=I1;
  for(int k=0;k<12;k++,d*=2){ double x0=(double)(lo-d), x1=(double)(hi+d); if(x0<=I0||x1>=I1) break;
    if(dsign(x0)==1&&dsign(x1)==-1){ *o0=x0; *o1=x1; return 1; } } return 0; }
/* numerics in long double: maximiser tA of psi on (0,1/3) */
static LD dpsi(LD t,LD l){ LD w1=1/(1+2*expl(l*(1-3*t))), w2=1/(2+expl(-l*(1-3*t))); return 2*logl((1-2*t)/t)+2*l*(w1-w2); }
static LD ddpsi(LD t,LD l){ LD w1=1/(1+2*expl(l*(1-3*t))), w2=1/(2+expl(-l*(1-3*t))); return -4/(1-2*t)-2/t+l*l*(4*w1+2*w2-4*(w2-w1)*(w2-w1)); }
static LD tstar(LD l){ /* psi' > 0 near 0, root tA: bisection on log t between 1e-300 and the first sign change */
  /* scan from small t upward for the first sign change of psi' */
  LD lo=1e-30L, hi; LD tt=lo; LD prev=dpsi(tt,l);
  for(int i=1;i<=4000;i++){ LD t2= (i<2000)? 1e-30L*expl(i*(logl(0.3L)-logl(1e-30L))/2000.0L) : 0.3L+(1.0L/3-0.3L)*(i-2000)/2000.0L;
    if(t2>=1.0L/3) break; LD v=dpsi(t2,l); if(prev>0&&v<=0){ lo=tt; hi=t2; goto bis; } prev=v; tt=t2; }
  return -1;
 bis: for(int i=0;i<200;i++){ LD m=0.5L*(lo+hi); if(dpsi(m,l)>0) lo=m; else hi=m; } return 0.5L*(lo+hi); }
static LD gib2(LD t,LD l){ return 1/(2+expl(-l*(1-3*t))); }
/* certified enclosure of q*eps at a point lambda: root of psi' in I_A by sign evaluation */
static int eps_at(double lam,double a,double b,arb_t qe){
  arb_t L,T,S,p[3],g[3],pw,dt; arb_init(L); arb_init(T); arb_init(S); arb_init(pw); arb_init(dt); for(int i=0;i<3;i++){ arb_init(p[i]); arb_init(g[i]); }
  arb_set_d(L,lam); arb_zero(S); int ok=0; double lo=a,hi=b; int clo=0,chi=0;
  for(int it=0;it<120;it++){ double m=0.5*(lo+hi); if(m<=lo||m>=hi) break; arb_set_d(T,m); pA(p,T,S); grads(g,pw,L,p);
    arb_mul_2exp_si(dt,g[0],1); arb_neg(dt,dt); arb_add(dt,dt,g[1],PREC); arb_add(dt,dt,g[2],PREC);
    if(arb_is_positive(dt)){ lo=m; clo=1; } else if(arb_is_negative(dt)){ hi=m; chi=1; } else break; }
  if(clo&&chi){ iv(T,lo,hi); pA(p,T,S); grads(g,pw,L,p); arb_mul_ui(qe,pw,3,PREC); ok=arb_is_finite(qe); }
  arb_clear(L); arb_clear(T); arb_clear(S); arb_clear(pw); arb_clear(dt); for(int i=0;i<3;i++){ arb_clear(p[i]); arb_clear(g[i]); } return ok; }
static double FA0,FA1,LA0,LA1; static long lastnb;
/* sign of 3x - 1, certified in Arb (0 if undecided) */
static int third_cmp(double x){ arb_t t; arb_init(t); arb_set_d(t,x); arb_mul_ui(t,t,3,PREC); arb_sub_ui(t,t,1,PREC);
  int s=arb_is_positive(t)?1:(arb_is_negative(t)?-1:0); arb_clear(t); return s; }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  if(argc<3){ fprintf(stderr,"usage: %s lam_lo lam_hi [h0] [budget]\n",argv[0]); return 2; }
  double lam_lo=atof(argv[1]), lam_hi=atof(argv[2]), h=argc>3?atof(argv[3]):1e-3; if(argc>4) BUDGET=atol(argv[4]);
  if(!(lam_lo>3&&lam_hi>lam_lo&&isfinite(lam_hi))){ fprintf(stderr,"need 3 < lam_lo < lam_hi\n"); return 2; }
  arb_init(LAM); arb_init(LAMM); arb_init(PREFv); arb_init(PREFm); arb_init(PWREF);
  double l0=lam_lo; long slabs=0, boxes=0, fails=0; clock_t c0=clock(); double hmin=1;
  double rep=lam_lo;
  while(l0<lam_hi){
    double l1=l0+h; if(l1>lam_hi) l1=lam_hi; if(!(l1>l0)){ printf("FAILED: degenerate slab at %.17g\n",l0); return 1; }
    L0=l0; L1=l1; LM=0.5*(l0+l1); iv(LAM,l0,l1); arb_set_d(LAMM,LM);
    LD ta0=tstar(l0), ta1=tstar(l1), tm=tstar(LM);
    int ok=(ta0>0&&ta1>0&&tm>0);
    if(ok){ TREF=(double)tm; setref();
      LD tb0=gib2(ta0,l0), tb1=gib2(ta1,l1);   /* B maximiser t = w2(p_A) */
      LD sa=fabsl(ta0-ta1), sb=fabsl(tb0-tb1);
      /* interval half-widths: a fraction of the distance to the nearest singular point */
      LD da=0.3L*fminl(fminl(ta0,ta1), 1.0L/3-fmaxl(ta0,ta1)), db=0.3L*fminl(fminl(tb0,tb1)-1.0L/3, 0.5L-fmaxl(tb0,tb1));
      int okc=0;
      for(int tr=0;tr<12&&!okc;tr++){
        IA0=(double)(fminl(ta0,ta1)-sa-da); IA1=(double)(fmaxl(ta0,ta1)+sa+da);
        IB0=(double)(fminl(tb0,tb1)-sb-db); IB1=(double)(fmaxl(tb0,tb1)+sb+db);
        if(IA0>0&&third_cmp(IA1)<0&&third_cmp(IB0)>0&&IB1<0.5&&cert_conc(IA0,IA1,0)&&cert_conc(IB0,IB1,0)) okc=1; else { da*=0.5L; db*=0.5L; } }
      if(okc){ if(cert_conc(0,IA1,0)) IA0=0; if(cert_conc(IB0,0.5,0)) IB1=0.5; }
      if(okc){ CMAX=-INFINITY; okc=cert_conc(IA0,IA1,0); KAPA=-CMAX; CMAX=-INFINITY; okc=okc&&cert_conc(IB0,IB1,0); KAPB=-CMAX;
        if(!tsbound(ta0,ta1,IA0,IA1,&TSA0,&TSA1)) KAPA=0;   /* STRIPC disabled on I_A */
        if(!tsbound(tb0,tb1,IB0,IB1,&TSB0,&TSB1)) KAPB=0; }
      ok=okc && cert_line(0,0.5,0);
      long nb=0; lastnb=0; if(ok){ SLA0=l0; SLA1=l1; SLT0=ta0; SLT1=ta1; ok=cert2d(&nb); boxes+=nb; lastnb=nb; } }
    if(!ok){ fails++; h*=0.5; if(h<1e-13){ printf("FAILED at lambda=%.17g\n",l0); return 1; } continue; }
    slabs++; if(h<hmin) hmin=h;
    if(getenv("Q3LOG")) fprintf(stderr,"slab %.17g %.17g IA %.17g %.17g IB %.17g %.17g kapA %.6g kapB %.6g TSA %.17g %.17g TSB %.17g %.17g boxes %ld\n",l0,l1,IA0,IA1,IB0,IB1,KAPA,KAPB,TSA0,TSA1,TSB0,TSB1,lastnb); if(slabs==1){ FA0=IA0; FA1=IA1; } LA0=IA0; LA1=IA1;
    if(l1>=rep){ printf("lam=[%.10g, %.10g] h=%.3g IA=[%.6g,%.6g] IB=[%.6g,%.6g] slabs=%ld boxes=%ld fails=%ld cnt far %ld/%ld fibA %ld stripA %ld fibB %ld stripB %ld stripcA %ld stripcB %ld  %.0fs\n",
        l0,l1,h,IA0,IA1,IB0,IB1,slabs,boxes,fails,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],cnt[5],cnt[6],cnt[7],(double)(clock()-c0)/CLOCKS_PER_SEC); rep=l1+0.05*(l1-3); }
    l0=l1; h*=1.3; }
  arb_t e; arb_init(e);
  LD t0=tstar(lam_lo), t1=tstar(lam_hi);
  double b0=(double)(t0*0.999L), b1=(double)(t0*1.001L), c0_=(double)(t1*0.999L), c1_=(double)(t1*1.001L);
  if(!(b0>=FA0&&b1<=FA1&&c0_>=LA0&&c1_<=LA1)){ printf("end bracket not inside I_A\n"); return 1; }
  char *es;
  int ok1=eps_at(lam_lo,b0,b1,e); es=arb_get_str(e,20,0); printf("q*eps(lam_lo) in %s (%s)\n",es,ok1?"certified":"FAIL"); flint_free(es);
  int ok2=eps_at(lam_hi,c0_,c1_,e); es=arb_get_str(e,20,0); printf("q*eps(lam_hi) in %s (%s)\n",es,ok2?"certified":"FAIL"); flint_free(es);
  if(!(ok1&&ok2)){ printf("NOT CERTIFIED: end enclosure failed\n"); return 1; }
  printf("CERTIFIED lambda in [%.17g, %.17g]: slabs %ld, boxes %ld, failed slab attempts %ld, min h %.3g, %.0f s\n",lam_lo,lam_hi,slabs,boxes,fails,hmin,(double)(clock()-c0)/CLOCKS_PER_SEC);
  return 0; }
