/* q5_certify.c (MO 293913, q = 5; NOTE.md, Theorem 5).  Rigorous FLINT/Arb certificate of statement (C5): for every
   lambda in [lam_lo, lam_hi], every global maximiser of
       Phi_lam(p) = H(p) + log sum_i exp(-lam p_i)          (p a law on 5 points)
   is, up to permutation, p_2(s) = (s, s, t, t, t), t = (1-2s)/3, with s in a closed interval I_A ⊂ (1/5, 1/2] or
   s in I_B ⊂ [0, 1/5), and psi(s) = Phi_lam(p_2(s)) is strictly concave on I_A and on I_B.

   Reduction used (NOTE.md, Lemma 5.1; not checked by this program): a maximiser p has all p_i > 0 and satisfies
   log p_i + (lam/Z) e^{-lam p_i} = const (Z = sum_j e^{-lam p_j}), so its values are roots of
   h(x) = log x + (lam/Z) e^{-lam x} - const, with h'(x) = (1 - f(x))/x, f(x) := lam^2 x e^{-lam x}/Z.
   h has at most 3 roots; the middle root (h' < 0 there) occurs at most once (second-order condition).
   Hence p is, up to permutation, on one of
     L1: (s, t,t,t,t), t = (1-s)/4, s in [0,1];      L2: (s,s, t,t,t), t = (1-2s)/3, s in [0,1/2];
     F(n1,1,n3), (n1,n3) in {(1,3),(2,2),(3,1)}: values s1 > s2 > s3 > 0 with multiplicities n1, 1, n3,
       s2 = 1 - n1 s1 - n3 s3 (parameters (s1, s3) in [1/5, 1/n1] x [0, 1/5]).
   Tests (lam in the slab ball LAM):
    FAR  : Phi_lam(p) < Phi_lam(p_ref) on the box for all lam in LAM (p_ref a fixed point of L2): naive enclosure,
           or the mean-value form of D = Phi_lam(p) - Phi_lam(p_ref) in (lam, parameters).
    ROLLE: (families only) if a maximiser had three distinct values s1 > s2 > s3, h would have roots s1, s2, s3, so by
           Rolle f(xi) = 1 for some xi in (s2, s1) and for some xi in (s3, s2).  Accept the box if sup f < 1 on
           [inf s2, sup s1] or on [inf s3, sup s2] (Z enclosed over the box).  Points of the box on the boundary of the
           family (s1 = s2 or s2 = s3) are points of L1 or L2 and are handled there.
    Line L2: psi'' < 0 on I_A and I_B (upper bound -n c^2/sup(v) for the -1/v terms), FAR on [0,1/2] minus I_A, I_B.
    Line L1: FAR on [0,1].
   At the two ends lam_lo, lam_hi the program brackets the zero s_A of psi' inside I_A of the first/last slab (signs of
   psi' at the bracket ends, psi'' < 0 on the bracket) and prints an enclosure of
   5 eps = 5 <p_2(s_A), Gibbs(p_2(s_A))>.
   build: cc -O2 q5_certify.c -lflint -lmpfr -lgmp -lm      usage: ./q5_certify lam_lo lam_hi [h0]
   Negative tests only (never in the published runs): Q5TEST_SHIFT=<ds> moves p_ref, Q5TEST_NOROLLE=1 disables ROLLE;
   both make the run for lam in [8, 8.05] fail.
   Prints CERTIFIED and exits 0 only if every slab and both end enclosures are certified. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
#include <flint/arb.h>
#define PREC 128
typedef long double LD;
static void iv(arb_t x,double lo,double hi){ arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi);
  arb_set_interval_arf(x,l,h,PREC); arf_clear(l); arf_clear(h); }
static int clip0(arb_t x){ arf_t l,h; arf_init(l); arf_init(h); arb_get_lbound_arf(l,x,PREC); arb_get_ubound_arf(h,x,PREC);
  int ok=1; if(arf_sgn(h)<0) ok=0; else if(arf_sgn(l)<0){ arf_zero(l); arb_set_interval_arf(x,l,h,PREC); }
  arf_clear(l); arf_clear(h); return ok; }
static void phi_pt(arb_t r,const arf_t t){ if(arf_is_zero(t)){ arb_zero(r); return; } arb_t x; arb_init(x); arb_set_arf(x,t);
  arb_log(r,x,PREC); arb_mul(r,r,x,PREC); arb_neg(r,r); arb_clear(x); }
/* enclosure of phi(x) = -x log x over a ball x ⊂ [0,1] (phi concave, increasing on [0,1/e], max 1/e) */
static void phi_iv(arb_t r,const arb_t x){
  arf_t l,h; arf_init(l); arf_init(h); arb_get_lbound_arf(l,x,PREC); arb_get_ubound_arf(h,x,PREC); if(arf_sgn(l)<0) arf_zero(l);
  arb_t a,b,ie; arb_init(a); arb_init(b); arb_init(ie); phi_pt(a,l); phi_pt(b,h);
  arf_t lo,hi,t; arf_init(lo); arf_init(hi); arf_init(t);
  arb_get_lbound_arf(lo,a,PREC); arb_get_lbound_arf(t,b,PREC); if(arf_cmp(t,lo)<0) arf_set(lo,t);
  arb_get_ubound_arf(hi,a,PREC); arb_get_ubound_arf(t,b,PREC); if(arf_cmp(t,hi)>0) arf_set(hi,t);
  arb_const_e(ie,PREC); arb_inv(ie,ie,PREC);
  arf_t el,eh; arf_init(el); arf_init(eh); arb_get_lbound_arf(el,ie,PREC); arb_get_ubound_arf(eh,ie,PREC);
  if(arf_cmp(l,eh)<=0 && arf_cmp(h,el)>=0){ if(arf_cmp(eh,hi)>0) arf_set(hi,eh); }
  arb_set_interval_arf(r,lo,hi,PREC);
  arf_clear(l); arf_clear(h); arf_clear(lo); arf_clear(hi); arf_clear(t); arf_clear(el); arf_clear(eh); arb_clear(a); arb_clear(b); arb_clear(ie); }

/* A layout: K distinct values v_k with multiplicities n_k (sum n_k = 5), affine in D <= 2 parameters:
   v_k = (c0n_k + sum_j cn_{jk} P_j) / den_k  (exact integers). */
typedef struct { int K, D, n[3]; long c0n[3], cn[2][3], den[3]; } Lay;
static void vals(arb_t v[3],const Lay *L,arb_t P[2]){
  arb_t t; arb_init(t);
  for(int k=0;k<L->K;k++){ arb_set_si(v[k],L->c0n[k]); for(int j=0;j<L->D;j++){ arb_mul_si(t,P[j],L->cn[j][k],PREC); arb_add(v[k],v[k],t,PREC); }
    arb_div_si(v[k],v[k],L->den[k],PREC); }
  arb_clear(t); }
static void coef(arb_t c,const Lay *L,int j,int k){ arb_set_si(c,L->cn[j][k]); arb_div_si(c,c,L->den[k],PREC); }
/* Z = sum n_k e^{-lam v_k}; r_k = e^{-lam v_k}/Z */
static void gibbs(arb_t r[3],arb_t Z,const Lay *L,const arb_t lam,arb_t v[3]){
  arb_t e; arb_init(e); arb_zero(Z);
  for(int k=0;k<L->K;k++){ arb_mul(e,lam,v[k],PREC); arb_neg(e,e); arb_exp(r[k],e,PREC); arb_addmul_si(Z,r[k],L->n[k],PREC); }
  for(int k=0;k<L->K;k++) arb_div(r[k],r[k],Z,PREC); arb_clear(e); }
static void Phi_naive(arb_t res,const Lay *L,const arb_t lam,arb_t v[3]){
  arb_t f,r[3],Z; arb_init(f); arb_init(Z); for(int k=0;k<3;k++) arb_init(r[k]);
  arb_zero(res); for(int k=0;k<L->K;k++){ phi_iv(f,v[k]); arb_addmul_si(res,f,L->n[k],PREC); }
  gibbs(r,Z,L,lam,v); arb_log(f,Z,PREC); arb_add(res,res,f,PREC);
  arb_clear(f); arb_clear(Z); for(int k=0;k<3;k++) arb_clear(r[k]); }
/* first derivatives dPhi/dP_j = sum_k n_k c_jk G_k, G_k = -log v_k - lam r_k (the -1 cancels: sum_k n_k c_jk = 0),
   and dPhi/dlam = -<p,r> = -sum n_k v_k r_k.  Needs v_k > 0. */
static void grad(arb_t g[2],arb_t pr,const Lay *L,const arb_t lam,arb_t v[3]){
  arb_t r[3],Z,G,c; arb_init(Z); arb_init(G); arb_init(c); for(int k=0;k<3;k++) arb_init(r[k]);
  gibbs(r,Z,L,lam,v); arb_zero(pr); for(int j=0;j<L->D;j++) arb_zero(g[j]);
  for(int k=0;k<L->K;k++){ arb_log(G,v[k],PREC); arb_addmul(G,lam,r[k],PREC); arb_neg(G,G);
    for(int j=0;j<L->D;j++){ coef(c,L,j,k); arb_mul_si(c,c,L->n[k],PREC); arb_addmul(g[j],c,G,PREC); }
    arb_mul(c,v[k],r[k],PREC); arb_addmul_si(pr,c,L->n[k],PREC); }
  arb_clear(Z); arb_clear(G); arb_clear(c); for(int k=0;k<3;k++) arb_clear(r[k]); }
static int allpos(const Lay *L,arb_t v[3]){ for(int k=0;k<L->K;k++) if(!arb_is_positive(v[k])) return 0; return 1; }

static const Lay LINE1={2,1,{1,4,0},{0,1,0},{{1,-1,0},{0,0,0}},{1,4,1}};
static const Lay LINE2={2,1,{2,3,0},{0,1,0},{{1,-2,0},{0,0,0}},{1,3,1}};
static Lay FAM[3];

/* slab globals */
static double L0,L1,LM; static arb_t LAM,LAMM,PREFv,PREFm,PRREF;
static double SREF, IA0,IA1,IB0,IB1, FIA0,FIA1,LIA0,LIA1;  /* first/last slab I_A */ static long cnt[6]; static long boxes;
static void setref(void){ arb_t P[2],v[3],g[2]; for(int i=0;i<3;i++) arb_init(v[i]); for(int j=0;j<2;j++){ arb_init(P[j]); arb_init(g[j]); }
  arb_set_d(P[0],SREF); vals(v,&LINE2,P); Phi_naive(PREFv,&LINE2,LAM,v); Phi_naive(PREFm,&LINE2,LAMM,v); grad(g,PRREF,&LINE2,LAM,v);
  for(int i=0;i<3;i++) arb_clear(v[i]); for(int j=0;j<2;j++){ arb_clear(P[j]); arb_clear(g[j]); } }
/* FAR on a parameter box lo[j]..hi[j] */
static int far(const Lay *L,const double *lo,const double *hi){
  int ok=0; arb_t P[2],v[3],d,Pm[2],vm[3],g[2],pr,u,x0,x1,dl;
  for(int j=0;j<2;j++){ arb_init(P[j]); arb_init(Pm[j]); arb_init(g[j]); } for(int k=0;k<3;k++){ arb_init(v[k]); arb_init(vm[k]); }
  arb_init(d); arb_init(pr); arb_init(u); arb_init(x0); arb_init(x1); arb_init(dl);
  for(int j=0;j<L->D;j++) iv(P[j],lo[j],hi[j]);
  vals(v,L,P); for(int k=0;k<L->K;k++) if(!clip0(v[k])){ ok=1; goto out; }   /* outside the simplex */
  Phi_naive(d,L,LAM,v); arb_sub(d,d,PREFv,PREC); if(arb_is_negative(d)){ ok=1; cnt[0]++; goto out; }
  if(allpos(L,v)){
    for(int j=0;j<L->D;j++) arb_set_d(Pm[j],0.5*(lo[j]+hi[j]));
    vals(vm,L,Pm); if(!allpos(L,vm)) goto out;
    Phi_naive(u,L,LAMM,vm); arb_sub(u,u,PREFm,PREC);
    grad(g,pr,L,LAM,v);
    for(int j=0;j<L->D;j++){ arb_set_d(x0,lo[j]); arb_set_d(x1,hi[j]); arb_sub(x0,x0,Pm[j],PREC); arb_sub(x1,x1,Pm[j],PREC);
      arb_union(x0,x0,x1,PREC); arb_addmul(u,g[j],x0,PREC); }
    arb_sub(dl,PRREF,pr,PREC); arb_set_d(x0,L0); arb_set_d(x1,L1); arb_sub(x0,x0,LAMM,PREC); arb_sub(x1,x1,LAMM,PREC);
    arb_union(x0,x0,x1,PREC); arb_addmul(u,dl,x0,PREC);
    if(arb_is_negative(u)){ ok=1; cnt[1]++; } }
 out:
  for(int j=0;j<2;j++){ arb_clear(P[j]); arb_clear(Pm[j]); arb_clear(g[j]); } for(int k=0;k<3;k++){ arb_clear(v[k]); arb_clear(vm[k]); }
  arb_clear(d); arb_clear(pr); arb_clear(u); arb_clear(x0); arb_clear(x1); arb_clear(dl); return ok; }
/* sup of f(xi) = lam^2 xi e^{-lam xi}/Z over xi in [a,b] (a >= 0), lam in LAM, Z a ball: < 1 certified? */
static int fsub1(const arb_t a,const arb_t b,const arb_t Z){
  arf_t al,bh; arf_init(al); arf_init(bh); arb_get_lbound_arf(al,a,PREC); arb_get_ubound_arf(bh,b,PREC); if(arf_sgn(al)<0) arf_zero(al);
  double A=arf_get_d(al,ARF_RND_FLOOR), B=arf_get_d(bh,ARF_RND_CEIL); int ok=1; arb_t X,f; arb_init(X); arb_init(f);
  if(!(A<=B)){ ok=0; goto out; }
  for(int i=0;i<8&&ok;i++){ double x0=A+(B-A)*i/8, x1= i==7?B:A+(B-A)*(i+1)/8; iv(X,x0,x1);
    arb_mul(f,LAM,X,PREC); arb_neg(f,f); arb_exp(f,f,PREC); arb_mul(f,f,X,PREC); arb_mul(f,f,LAM,PREC); arb_mul(f,f,LAM,PREC);
    arb_div(f,f,Z,PREC); arb_sub_ui(f,f,1,PREC); if(!arb_is_negative(f)) ok=0; }
 out: arf_clear(al); arf_clear(bh); arb_clear(X); arb_clear(f); return ok; }
static int rolle(const Lay *L,const double *lo,const double *hi){
  arb_t P[2],v[3],r[3],Z; for(int j=0;j<2;j++) arb_init(P[j]); for(int k=0;k<3;k++){ arb_init(v[k]); arb_init(r[k]); } arb_init(Z);
  for(int j=0;j<2;j++) iv(P[j],lo[j],hi[j]); vals(v,L,P); for(int k=0;k<3;k++) clip0(v[k]);
  gibbs(r,Z,L,LAM,v);
  int ok= fsub1(v[1],v[0],Z) || fsub1(v[2],v[1],Z);
  for(int j=0;j<2;j++) arb_clear(P[j]); for(int k=0;k<3;k++){ arb_clear(v[k]); arb_clear(r[k]); } arb_clear(Z); return ok; }
/* is the family box certainly outside {s1 >= s2 >= s3 >= 0}? s1 - s2 = (n1+1)s1 + n3 s3 - 1, s2 - s3 = 1 - n1 s1 - (n3+1)s3 */
static int fam_out(const Lay *L,const double *lo,const double *hi){
  arb_t a,b,t; arb_init(a); arb_init(b); arb_init(t); int n1=L->n[0], n3=L->n[2];
  iv(a,lo[0],hi[0]); iv(b,lo[1],hi[1]);
  arb_mul_si(t,a,n1+1,PREC); arb_addmul_si(t,b,n3,PREC); arb_sub_ui(t,t,1,PREC); int o1=arb_is_negative(t);
  arb_mul_si(t,a,-n1,PREC); arb_addmul_si(t,b,-(n3+1),PREC); arb_add_ui(t,t,1,PREC); int o2=arb_is_negative(t);
  arb_clear(a); arb_clear(b); arb_clear(t); return o1||o2; }
static long budget;
static int fam_box(const Lay *L,double a0,double a1,double b0,double b1,int depth){
  double lo[2]={a0,b0}, hi[2]={a1,b1};
  if(--budget<0) return 0;
  if(fam_out(L,lo,hi)){ cnt[2]++; boxes++; return 1; }
  if(far(L,lo,hi)){ boxes++; return 1; }
  if(!getenv("Q5TEST_NOROLLE") && rolle(L,lo,hi)){ cnt[3]++; boxes++; return 1; }   /* env: negative test only */
  if(depth>44) return 0;
  if(a1-a0 >= b1-b0){ double m=0.5*(a0+a1); return fam_box(L,a0,m,b0,b1,depth+1)&&fam_box(L,m,a1,b0,b1,depth+1); }
  double m=0.5*(b0+b1); return fam_box(L,a0,a1,b0,m,depth+1)&&fam_box(L,a0,a1,m,b1,depth+1); }
static int line_far(const Lay *L,double s0,double s1,int depth){
  if(--budget<0) return 0;
  if(far(L,&s0,&s1)){ boxes++; return 1; } if(depth>50) return 0; double m=0.5*(s0+s1);
  return line_far(L,s0,m,depth+1)&&line_far(L,m,s1,depth+1); }
/* upper bound of psi'' on L2 over s in [s0,s1], lam in LAM, negative?
   psi'' = sum_k n_k c_k^2 (-1/v_k) + lam^2 [sum_k n_k r_k c_k^2 - (sum_k n_k r_k c_k)^2]   (c = dv/ds) */
static int concave_box(double s0,double s1){
  const Lay *L=&LINE2; arb_t P[2],v[3],r[3],Z,c,a1,a2,t,h; arb_init(P[0]); arb_init(P[1]); for(int k=0;k<3;k++){ arb_init(v[k]); arb_init(r[k]); }
  arb_init(Z); arb_init(c); arb_init(a1); arb_init(a2); arb_init(t); arb_init(h); int ok=0;
  iv(P[0],s0,s1); vals(v,L,P); for(int k=0;k<2;k++) if(!clip0(v[k])) goto out;
  gibbs(r,Z,L,LAM,v); arb_zero(a1); arb_zero(a2); arb_zero(h);
  for(int k=0;k<2;k++){ coef(c,L,0,k); arb_mul(t,c,c,PREC); arb_mul_si(t,t,L->n[k],PREC);
    arf_t u; arf_init(u); arb_get_ubound_arf(u,v[k],PREC); arb_t ub; arb_init(ub); arb_set_arf(ub,u); arf_clear(u);
    arb_div(ub,t,ub,PREC); arb_sub(h,h,ub,PREC); arb_clear(ub);               /* -n c^2/sup v  >=  -n c^2 / v */
    arb_addmul(a1,t,r[k],PREC); arb_mul_si(t,c,L->n[k],PREC); arb_addmul(a2,t,r[k],PREC); }
  arb_mul(a2,a2,a2,PREC); arb_sub(a1,a1,a2,PREC); arb_mul(t,LAM,LAM,PREC); arb_addmul(h,t,a1,PREC);
  ok=arb_is_negative(h);
 out: arb_clear(P[0]); arb_clear(P[1]); for(int k=0;k<3;k++){ arb_clear(v[k]); arb_clear(r[k]); }
  arb_clear(Z); arb_clear(c); arb_clear(a1); arb_clear(a2); arb_clear(t); arb_clear(h); return ok; }
static int concave_iv(double s0,double s1,int depth){
  if(concave_box(s0,s1)) return 1; if(depth>30) return 0; double m=0.5*(s0+s1);
  return concave_iv(s0,m,depth+1)&&concave_iv(m,s1,depth+1); }
/* double-precision psi on L2 at lambda */
static LD psi_d(LD s,LD lam){ LD t=(1-2*s)/3; LD H=0; if(s>0) H-=2*s*logl(s); if(t>0) H-=3*t*logl(t);
  return H+logl(2*expl(-lam*s)+3*expl(-lam*t)); }
static LD argmax_d(LD a,LD b,LD lam){ for(int i=0;i<200;i++){ LD m1=a+(b-a)*0.381966L, m2=b-(b-a)*0.381966L;
    if(psi_d(m1,lam)<psi_d(m2,lam)) a=m1; else b=m2; } return 0.5*(a+b); }
/* the sign of psi'(s) at point lam (ball): +1, -1 or 0 */
static int dpsi_sign(double s,const arb_t lam){ arb_t P[2],v[3],g[2],pr; arb_init(P[0]); arb_init(P[1]); arb_init(g[0]); arb_init(g[1]); arb_init(pr);
  for(int k=0;k<3;k++) arb_init(v[k]); arb_set_d(P[0],s); vals(v,&LINE2,P); grad(g,pr,&LINE2,lam,v);
  int sg= arb_is_positive(g[0])?1:(arb_is_negative(g[0])?-1:0);
  arb_clear(P[0]); arb_clear(P[1]); arb_clear(g[0]); arb_clear(g[1]); arb_clear(pr); for(int k=0;k<3;k++) arb_clear(v[k]); return sg; }
/* q eps at an end lam = x: bracket s_A, check concavity on the bracket at lam = x, enclose 5 <p, r> */
static int end_eps(double x,arb_t e5,double ia0,double ia1){
  L0=L1=LM=x; arb_set_d(LAM,x); arb_set_d(LAMM,x);
  double sA=(double)argmax_d(0.2L,0.5L,x), w=1e-14; int ok=0;
  for(int tr=0;tr<30&&!ok;tr++,w*=4){ double a=sA-w,b=sA+w; if(a<=0.2||b>0.5) break;
    if(ia0<=a && b<=ia1 && dpsi_sign(a,LAM)>0 && dpsi_sign(b,LAM)<0 && concave_iv(a,b,0)){ ok=1;
      arb_t P[2],v[3],r[3],Z,t; arb_init(P[0]); arb_init(P[1]); arb_init(Z); arb_init(t); for(int k=0;k<3;k++){ arb_init(v[k]); arb_init(r[k]); }
      iv(P[0],a,b); vals(v,&LINE2,P); gibbs(r,Z,&LINE2,LAM,v); arb_zero(e5);
      for(int k=0;k<2;k++){ arb_mul(t,v[k],r[k],PREC); arb_addmul_si(e5,t,LINE2.n[k],PREC); } arb_mul_ui(e5,e5,5,PREC); if(!arb_is_finite(e5)) ok=0;
      arb_clear(P[0]); arb_clear(P[1]); arb_clear(Z); arb_clear(t); for(int k=0;k<3;k++){ arb_clear(v[k]); arb_clear(r[k]); } } }
  return ok; }
/* one slab: returns 1 if certified */
static int slab(double l0,double l1){
  L0=l0; L1=l1; LM=0.5*(l0+l1); iv(LAM,l0,l1); arb_set_d(LAMM,LM);
  double sA=(double)argmax_d(0.2L,0.5L,LM), sB=(double)argmax_d(0.0L,0.2L,LM);
  SREF=sA; if(getenv("Q5TEST_SHIFT")) SREF=sA+atof(getenv("Q5TEST_SHIFT")); setref();   /* negative test only */
  /* I_A, I_B: largest certified concave intervals around sA, sB from a list of half-widths */
  static const double cw[]={0.08,0.04,0.02,0.01,0.005,0.0025,0.00125,6e-4,3e-4,1.5e-4,7e-5,3e-5,1e-5,3e-6,1e-6};
  int okA=0, okB=0;
  for(int i=0;i<15&&!okA;i++){ IA0=sA-cw[i]; IA1=sA+cw[i]; if(IA0<=0.2) IA0=0.2+0.25*(sA-0.2); if(IA1>0.5) IA1=0.5;
    if(IA0<sA && concave_iv(IA0,IA1,0)) okA=1; }
  for(int i=0;i<15&&!okB;i++){ IB0=sB-cw[i]; IB1=sB+cw[i]; if(IB0<0) IB0=0; if(IB1>=0.2) IB1=0.2-0.25*(0.2-sB);
    if(sB<IB1 && concave_iv(IB0,IB1,0)) okB=1; }
  if(!okA||!okB) return 0;
  /* I_A in (1/5, 1/2] and I_B in [0, 1/5), checked exactly */
  { arb_t t; arb_init(t); int ok; arb_set_d(t,IB1); arb_mul_ui(t,t,5,PREC); arb_sub_ui(t,t,1,PREC); ok=arb_is_negative(t);
    arb_set_d(t,IA0); arb_mul_ui(t,t,5,PREC); arb_sub_ui(t,t,1,PREC); ok=ok&&arb_is_positive(t); arb_clear(t); if(!ok) return 0; }
  budget=4000000;
  if(IB0>0 && !line_far(&LINE2,0,IB0,0)) return 0;
  if(!line_far(&LINE2,IB1,IA0,0)) return 0;
  if(IA1<0.5 && !line_far(&LINE2,IA1,0.5,0)) return 0;
  if(!line_far(&LINE1,0,1,0)) return 0;
  for(int f=0;f<3;f++){ const Lay *L=&FAM[f]; double a1=1.0/L->n[0];
    /* grid over [0.2 - 1e-9, 1/n1 + 1e-9] x [-1e-9, 0.2 + 1e-9], which contains [1/5, 1/n1] x [0, 1/5] despite the
       rounding of the doubles 0.2 and 1/n1 (out-of-simplex parts are handled by clip0 and fam_out) */
    double s1lo=0.2-1e-9, s1hi=a1+1e-9, s3lo=-1e-9, s3hi=0.2+1e-9;
    int G=8; for(int i=0;i<G;i++) for(int j=0;j<G;j++)
      if(!fam_box(L,s1lo+(s1hi-s1lo)*i/G, i==G-1?s1hi:s1lo+(s1hi-s1lo)*(i+1)/G, s3lo+(s3hi-s3lo)*j/G, j==G-1?s3hi:s3lo+(s3hi-s3lo)*(j+1)/G,0)) return 0; }
  return 1; }
/* print certified bounds lo <= x <= hi: the bounds are rounded outward to doubles, and each double d is printed as a
   17-significant-digit decimal that is certified (Arb comparison of the parsed decimal with d) to lie on the outer side
   of d; if the nearest decimal does not, d is moved outward by one ulp and the check is repeated. */
static void pr_dec(char *buf,double d,int up){ arb_t a,b; arb_init(a); arb_init(b); arb_set_d(b,d); double e=d;
  for(int it=0;it<100;it++){ snprintf(buf,64,"%.16e",e); arb_set_str(a,buf,PREC);
    if(up ? arb_ge(a,b) : arb_le(a,b)) break; e=nextafter(e, up?INFINITY:-INFINITY); }
  if(!(up ? arb_ge(a,b) : arb_le(a,b))){ printf("FAILED: could not print an outward decimal\n"); exit(1); }
  arb_clear(a); arb_clear(b); }
static void pr_bounds(const char *nm,const arb_t x){ arf_t l,h; arf_init(l); arf_init(h); arb_get_lbound_arf(l,x,PREC); arb_get_ubound_arf(h,x,PREC);
  char bl[64],bh[64]; pr_dec(bl,arf_get_d(l,ARF_RND_FLOOR),0); pr_dec(bh,arf_get_d(h,ARF_RND_CEIL),1);
  printf("%s in [%s, %s] (certified; printed decimals rounded outward)\n",nm,bl,bh); arf_clear(l); arf_clear(h); }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  if(argc<3){ fprintf(stderr,"usage: %s lam_lo lam_hi [h0]\n",argv[0]); return 2; }
  double lo=atof(argv[1]), hi=atof(argv[2]), h=argc>3?atof(argv[3]):1e-2;
  if(!(5<lo&&lo<hi&&hi<1e3&&h>0)){ fprintf(stderr,"need 5 < lam_lo < lam_hi\n"); return 2; }
  int ns[3][2]={{1,3},{2,2},{3,1}};
  for(int f=0;f<3;f++){ Lay L={3,2,{ns[f][0],1,ns[f][1]},{0,1,0},{{1,-ns[f][0],0},{0,-ns[f][1],1}},{1,1,1}}; FAM[f]=L; }
  arb_init(LAM); arb_init(LAMM); arb_init(PREFv); arb_init(PREFm); arb_init(PRREF);
  double l0=lo; long slabs=0, fails=0; clock_t c0=clock(); double rep=lo, hmin=1;
  while(l0<hi){
    double l1=l0+h; if(l1>hi) l1=hi;
    if(slab(l0,l1)){ slabs++; if(h<hmin) hmin=h; if(slabs==1){ FIA0=IA0; FIA1=IA1; } LIA0=IA0; LIA1=IA1;
      if(getenv("Q5LOG")) fprintf(stderr,"slab %.17g %.17g IA %.17g %.17g IB %.17g %.17g boxes %ld\n",l0,l1,IA0,IA1,IB0,IB1,boxes);
      if(l1>=rep){ printf("lam=[%.10g, %.10g] h=%.3g IA=[%.6g,%.6g] IB=[%.6g,%.6g] slabs=%ld boxes=%ld fails=%ld far %ld/%ld out %ld rolle %ld %.0fs\n",
          l0,l1,h,IA0,IA1,IB0,IB1,slabs,boxes,fails,cnt[0],cnt[1],cnt[2],cnt[3],(double)(clock()-c0)/CLOCKS_PER_SEC); rep=l1+0.05*(l1-5); }
      l0=l1; h*=1.5; }
    else { fails++; h*=0.25; if(h<1e-9){ printf("FAILED at lambda %.17g\n",l0); return 1; } } }
  arb_t e5; arb_init(e5);
  if(!end_eps(lo,e5,FIA0,FIA1)){ printf("FAILED: end enclosure at lam_lo\n"); return 1; } pr_bounds("5*eps(lam_lo)",e5);
  if(!end_eps(hi,e5,LIA0,LIA1)){ printf("FAILED: end enclosure at lam_hi\n"); return 1; } pr_bounds("5*eps(lam_hi)",e5);
  printf("CERTIFIED lambda in [%.17g, %.17g]: slabs %ld, boxes %ld, failed slab attempts %ld, min h %.3g, %.0f s\n",lo,hi,slabs,boxes,fails,hmin,(double)(clock()-c0)/CLOCKS_PER_SEC);
  return 0; }
