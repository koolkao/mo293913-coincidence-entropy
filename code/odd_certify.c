/* odd_certify.c (MO 293913, Corollary 3.1 in NOTE.md). Rigorous FLINT/Arb check of (H1)-(H4) of Theorem 3 along the
   balanced two-block KKT family (reduction: NOTE.md, "Certified ranges"). Each margin M(a) (H2: 1-u_k v_k; H3; H4) is bounded on an
   a-box by the mean-value form  M(box) in M(mid) + M'(box) * [a0-mid, a1-mid],  with M' from forward-mode
   differentiation in ball arithmetic (b'(a) = g_th'(a)/g_{1-th}'(b), w' = c' w/(w+1)), and also by the naive
   enclosure; a margin is accepted if either lower bound is > 0.  This is efficient near the cusp eps -> 1/q.
   build: cc -O2 odd_certify.c -lflint -lmpfr -lgmp -lm
   usage: ./odd_certify q epsq_hi epsq_lo claim_hi claim_lo
     epsq_hi, epsq_lo (doubles): search targets used to choose the a-range (unverified double arithmetic);
     claim_hi, claim_lo (exact rationals "n/d"): the claimed range. The program prints CERTIFIED and exits 0 only if
     every box passes AND certified Arb comparisons give q*eps(a_lo) >= claim_hi and q*eps(a_hi) <= claim_lo.
     e.g. ./odd_certify 7 0.9999 1e-8 9999/10000 100000004/10000000000000000 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <flint/arb.h>
#include <flint/fmpq.h>
#define PREC 192
typedef struct { arb_t v, d; } dual;
static void di(dual *x){ arb_init(x->v); arb_init(x->d); }
static void dc(dual *x){ arb_clear(x->v); arb_clear(x->d); }
static void dadd(dual *r,const dual *x,const dual *y){ arb_add(r->v,x->v,y->v,PREC); arb_add(r->d,x->d,y->d,PREC); }
static void dsub(dual *r,const dual *x,const dual *y){ arb_sub(r->v,x->v,y->v,PREC); arb_sub(r->d,x->d,y->d,PREC); }
static void dmul(dual *r,const dual *x,const dual *y){ arb_t t; arb_init(t);
  arb_mul(t,x->d,y->v,PREC); arb_addmul(t,x->v,y->d,PREC); arb_mul(r->v,x->v,y->v,PREC); arb_swap(r->d,t); arb_clear(t); }
static void ddiv(dual *r,const dual *x,const dual *y){ arb_t t,s; arb_init(t); arb_init(s);
  arb_mul(t,x->d,y->v,PREC); arb_submul(t,x->v,y->d,PREC); arb_mul(s,y->v,y->v,PREC); arb_div(t,t,s,PREC);
  arb_div(r->v,x->v,y->v,PREC); arb_swap(r->d,t); arb_clear(t); arb_clear(s); }
static void dlog(dual *r,const dual *x){ arb_div(r->d,x->d,x->v,PREC); arb_log(r->v,x->v,PREC); }
static void daddsi(dual *r,const dual *x,long c){ arb_add_si(r->v,x->v,c,PREC); arb_set(r->d,x->d); }
static arb_t THb, OMb; static double TH; static int Q;
static void interval(arb_t x,double lo,double hi){ arf_t l,h; arf_init(l); arf_init(h); arf_set_d(l,lo); arf_set_d(h,hi);
  arb_set_interval_arf(x,l,h,PREC); arf_clear(l); arf_clear(h); }
/* ell_t(x) = log((1+(1-t)x)/(1-t x)), with t given by (tt, 1-t = t1) */
static void gfun(arb_t g, arb_t gp, const arb_struct *tt, const arb_struct *t1, const arb_t x){
  arb_t n,d,l,s; arb_init(n); arb_init(d); arb_init(l); arb_init(s);
  arb_mul(n,x,t1,PREC); arb_add_ui(n,n,1,PREC); arb_mul(d,x,tt,PREC); arb_neg(d,d); arb_add_ui(d,d,1,PREC);
  arb_div(l,n,d,PREC); arb_log(l,l,PREC); arb_mul(g,x,l,PREC);
  if(gp){ arb_div(s,t1,n,PREC); arb_t s2; arb_init(s2); arb_div(s2,tt,d,PREC); arb_add(s,s,s2,PREC); arb_mul(s,s,x,PREC);
    arb_add(gp,l,s,PREC); arb_clear(s2); }
  arb_clear(n); arb_clear(d); arb_clear(l); arb_clear(s); }
static double broot(double a,int side){ arb_t A,ga,B,gb,h; arb_init(A); arb_init(ga); arb_init(B); arb_init(gb); arb_init(h);
  arb_set_d(A,a); gfun(ga,NULL,THb,OMb,A); double lo=0,hi=1.0/(1.0-TH); int hiok=0; /* lo=0 is valid: b(a)>0 */
  for(int it=0;it<200;it++){ double mid=0.5*(lo+hi); if(mid<=lo||mid>=hi) break;
    arb_set_d(B,mid); gfun(gb,NULL,OMb,THb,B); arb_sub(h,gb,ga,PREC);
    if(arb_is_negative(h)) lo=mid; else if(arb_is_positive(h)){ hi=mid; hiok=1; } else break; }
  if(side>0 && !hiok) hi=NAN;   /* upper bound never certified: callers test isfinite() and fail */
  arb_clear(A); arb_clear(ga); arb_clear(B); arb_clear(gb); arb_clear(h); return side<0?lo:hi; }
static int wbounds(arb_t w, const arb_t c){ /* ball containing every root of w+log w = c, c in ball */
  arf_t cl,ch; arf_init(cl); arf_init(ch); arb_get_lbound_arf(cl,c,PREC); arb_get_ubound_arf(ch,c,PREC);
  double res[2]; int ok=1, cert[2]={0,0}; arb_t C,W,f; arb_init(C); arb_init(W); arb_init(f);
  for(int sd=0;sd<2;sd++){ arb_set_arf(C, sd?ch:cl); double lo=1e-300,hi=1e3;
    for(int it=0;it<2100;it++){ double mid=0.5*(lo+hi); if(mid<=lo||mid>=hi) break;
      arb_set_d(W,mid); arb_log(f,W,PREC); arb_add(f,f,W,PREC); arb_sub(f,f,C,PREC);
      if(arb_is_positive(f)){ hi=mid; if(sd) cert[1]=1; } else if(arb_is_negative(f)){ lo=mid; if(!sd) cert[0]=1; } else break; }
    res[sd]= sd?hi:lo; }
  ok = cert[0] && cert[1];   /* both bracket ends certified by a sign evaluation */
  interval(w,res[0],res[1]); arf_clear(cl); arf_clear(ch); arb_clear(C); arb_clear(W); arb_clear(f); return ok; }
/* evaluate margins M[0..3] = (1-u1v1, 1-u3v3, H3, H4) as duals, for A (ball) and B (ball);
   returns 0 if the domain is not certified */
static int margins(dual M[4], const arb_t A, const arb_t B){
  dual a,b,P1,P3,R1,R3,L,u1,u3,v1,v3,t,s,c,w,one; dual *all[]={&a,&b,&P1,&P3,&R1,&R3,&L,&u1,&u3,&v1,&v3,&t,&s,&c,&w,&one};
  for(int i=0;i<16;i++) di(all[i]);
  int ok=1; arb_set(a.v,A); arb_one(a.d); arb_set(b.v,B);
  arb_t gpa,gpb,tmp; arb_init(gpa); arb_init(gpb); arb_init(tmp);
  gfun(tmp,gpa,THb,OMb,A); gfun(tmp,gpb,OMb,THb,B); arb_div(b.d,gpa,gpb,PREC);
  arb_one(one.v); arb_zero(one.d);
  arb_mul(P1.v,A,OMb,PREC); arb_add_ui(P1.v,P1.v,1,PREC); arb_set(P1.d,OMb);
  arb_mul(P3.v,A,THb,PREC); arb_sub_ui(P3.v,P3.v,1,PREC); arb_neg(P3.v,P3.v); arb_neg(P3.d,THb);
  arb_mul(R1.v,B,OMb,PREC); arb_sub_ui(R1.v,R1.v,1,PREC); arb_neg(R1.v,R1.v); arb_mul(R1.d,b.d,OMb,PREC); arb_neg(R1.d,R1.d);
  arb_mul(R3.v,B,THb,PREC); arb_add_ui(R3.v,R3.v,1,PREC); arb_mul(R3.d,b.d,THb,PREC);
  if(!(arb_is_positive(A)&&arb_is_positive(B)&&arb_is_positive(P3.v)&&arb_is_positive(R1.v))){ ok=0; goto done; }
  ddiv(&L,&P1,&P3); dlog(&L,&L); ddiv(&L,&L,&b);
  dmul(&u1,&L,&P1); dmul(&u3,&L,&P3); dmul(&v1,&L,&R1); dmul(&v3,&L,&R3);
  dmul(&t,&u1,&v1); dsub(&M[0],&one,&t); dmul(&t,&u3,&v3); dsub(&M[1],&one,&t);
  daddsi(&t,&u1,1); daddsi(&s,&v1,1); dmul(&t,&t,&s); daddsi(&s,&u3,1); daddsi(&c,&v3,1); dmul(&s,&s,&c); /* s=(1+u3)(1+v3) */
  dsub(&M[2],&t,&s);
  dmul(&c,&u3,&v3); dlog(&c,&c); dadd(&c,&c,&u3); dadd(&c,&c,&v3); arb_mul_2exp_si(c.v,c.v,-1); arb_mul_2exp_si(c.d,c.d,-1);
  if(!wbounds(w.v,c.v)){ ok=0; goto done; } arb_add_ui(tmp,w.v,1,PREC); arb_div(tmp,w.v,tmp,PREC); arb_mul(w.d,c.d,tmp,PREC);
  daddsi(&w,&w,1); dmul(&w,&w,&w); dsub(&M[3],&s,&w);
 done:
  for(int i=0;i<16;i++) dc(all[i]); arb_clear(gpa); arb_clear(gpb); arb_clear(tmp); return ok; }
static long nfail[5];
static int check(double a0,double a1){
  double mid=0.5*(a0+a1); int res=0;
  dual Mb[4],Mm[4]; for(int i=0;i<4;i++){ di(&Mb[i]); di(&Mm[i]); }
  arb_t A,B,Am,Bm,D,e; arb_init(A); arb_init(B); arb_init(Am); arb_init(Bm); arb_init(D); arb_init(e);
  double bl=broot(a0,-1), bu=broot(a1,+1), bml=broot(mid,-1), bmu=broot(mid,+1);
  if(!isfinite(bu)||!isfinite(bmu)||!(bl<=bu)||!(bml<=bmu)){ res=1; goto done; }
  interval(A,a0,a1); interval(B,bl,bu);
  arb_set_d(Am,mid); interval(Bm,bml,bmu);
  arb_t x0,x1; arb_init(x0); arb_init(x1); arb_set_d(x0,a0); arb_set_d(x1,a1); arb_sub(x0,x0,Am,PREC); arb_sub(x1,x1,Am,PREC);
  arb_union(D,x0,x1,PREC); arb_clear(x0); arb_clear(x1);
  if(!margins(Mb,A,B)||!margins(Mm,Am,Bm)){ res=1; goto done; }
  for(int k=0;k<4;k++){
    if(arb_is_positive(Mb[k].v)) continue;
    arb_mul(e,Mb[k].d,D,PREC); arb_add(e,e,Mm[k].v,PREC);
    if(!arb_is_positive(e)){ res= k<2?2:(k==2?3:4); goto done; } }
 done:
  for(int i=0;i<4;i++){ dc(&Mb[i]); dc(&Mm[i]); } arb_clear(A); arb_clear(B); arb_clear(Am); arb_clear(Bm); arb_clear(D); arb_clear(e);
  return res; }
static double gd(double t,double x){ return x*log((1+(1-t)*x)/(1-t*x)); }
static double bd(double a){ double lo=0,hi=1/(1-TH); for(int i=0;i<200;i++){ double m=0.5*(lo+hi); if(gd(1-TH,m)<gd(TH,a)) lo=m; else hi=m;} return 0.5*(lo+hi);}
static double a_for(double eq){ double lo=0,hi=1/TH; for(int i=0;i<200;i++){ double m=0.5*(lo+hi); if(1-TH*(1-TH)*m*bd(m)>eq) lo=m; else hi=m;} return 0.5*(lo+hi);}
/* print a decimal bound of x rounded outward: dir<0 gives a number <= x, dir>0 a number >= x (x > 0) */
static void print_dir(const arf_t x,int dir){
  double xd=arf_get_d(x,ARF_RND_NEAR); int e=(int)floor(log10(xd)); int n=11-e; /* 12 significant digits */
  fmpz_t p,z; fmpz_init(p); fmpz_init(z); fmpz_ui_pow_ui(p,10,n); arf_t y; arf_init(y);
  arf_mul_fmpz(y,x,p,ARF_PREC_EXACT,ARF_RND_DOWN); arf_get_fmpz(z,y,dir<0?ARF_RND_FLOOR:ARF_RND_CEIL);
  char *zs=fmpz_get_str(NULL,10,z); printf("%se-%d",zs,n); flint_free(zs); fmpz_clear(p); fmpz_clear(z); arf_clear(y); }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IOLBF,0);
  if(argc!=6){ fprintf(stderr,"usage: %s q epsq_hi epsq_lo claim_hi claim_lo   (claims as exact rationals n/d)\n",argv[0]); return 2; }
  Q=atoi(argv[1]); if(Q<7||Q%2==0){ fprintf(stderr,"q must be odd and >= 7\n"); return 2; } int m=(Q-1)/2; TH=(double)m/Q;
  char *end; double eh=strtod(argv[2],&end); if(*end){ fprintf(stderr,"bad epsq_hi\n"); return 2; }
  double el=strtod(argv[3],&end); if(*end){ fprintf(stderr,"bad epsq_lo\n"); return 2; }
  if(!(isfinite(eh)&&isfinite(el)&&0<el&&el<eh&&eh<1)){ fprintf(stderr,"need 0 < epsq_lo < epsq_hi < 1\n"); return 2; }
  fmpq_t ch,cl; fmpq_init(ch); fmpq_init(cl);
  if(fmpq_set_str(ch,argv[4],10)||fmpq_set_str(cl,argv[5],10)){ fprintf(stderr,"bad claim (use n/d)\n"); return 2; }
  arb_init(THb); arb_init(OMb); arb_set_ui(THb,m); arb_div_ui(THb,THb,Q,PREC); arb_set_ui(OMb,m+1); arb_div_ui(OMb,OMb,Q,PREC);
  double alo=a_for(eh), ahi=a_for(el);
  if(!(isfinite(alo)&&isfinite(ahi)&&0<alo&&alo<ahi&&ahi<1/TH)){ fprintf(stderr,"bad a-range [%g,%g]\n",alo,ahi); return 2; }
  int cap=1<<22; double *s0=malloc(cap*sizeof(double)),*s1=malloc(cap*sizeof(double)); int *dp=malloc(cap*sizeof(int));
  if(!s0||!s1||!dp){ fprintf(stderr,"out of memory\n"); return 2; }
  int top=0; s0[top]=alo; s1[top]=ahi; dp[top]=0; top++; long nbox=0; int maxd=0;
  while(top>0){ top--; double a0=s0[top],a1=s1[top]; int d=dp[top];
    int r=check(a0,a1);
    if(r==0){ nbox++; if(d>maxd) maxd=d; continue; }
    nfail[r]++; double mid=0.5*(a0+a1);
    if(d>=60||mid<=a0||mid>=a1||top+2>=cap){ printf("q=%d FAILED box [%.17g,%.17g] reason %d\n",Q,a0,a1,r); return 1; }
    s0[top]=mid; s1[top]=a1; dp[top]=d+1; top++; s0[top]=a0; s1[top]=mid; dp[top]=d+1; top++; }
  double bhi=broot(alo,+1), blo=broot(ahi,-1);
  if(!isfinite(bhi)||!isfinite(blo)){ printf("q=%d FAILED: endpoint bracket for b not certified\n",Q); return 1; }
  arb_t e1,e2,tb,c; arb_init(e1); arb_init(e2); arb_init(tb); arb_init(c);
  /* b(alo) < bhi gives q*eps(alo) = 1 - th(1-th) alo b(alo) > 1 - th(1-th) alo bhi =: e1 ; similarly e2 >= q*eps(ahi) */
  arb_set_d(e1,alo); arb_set_d(tb,bhi); arb_mul(e1,e1,tb,PREC); arb_mul(e1,e1,THb,PREC); arb_mul(e1,e1,OMb,PREC);
  arb_set_d(e2,ahi); arb_set_d(tb,blo); arb_mul(e2,e2,tb,PREC); arb_mul(e2,e2,THb,PREC); arb_mul(e2,e2,OMb,PREC);
  arb_sub_ui(e1,e1,1,PREC); arb_neg(e1,e1); arb_sub_ui(e2,e2,1,PREC); arb_neg(e2,e2);
  arf_t lb,ub; arf_init(lb); arf_init(ub); arb_get_lbound_arf(lb,e1,PREC); arb_get_ubound_arf(ub,e2,PREC);
  int okf=arb_is_finite(e1)&&arb_is_finite(e2);
  arb_set_fmpq(c,ch,PREC); arb_sub(c,e1,c,PREC); int okh=okf&&arb_is_nonnegative(c);
  arb_set_fmpq(c,cl,PREC); arb_sub(c,c,e2,PREC); int okl=okf&&arb_is_nonnegative(c);
  printf("q=%d boxes: %ld (splits: dom %ld, H2 %ld, H3 %ld, H4 %ld; max depth %d); a in [%.17g, %.17g]\n",
         Q,nbox,nfail[1],nfail[2],nfail[3],nfail[4],maxd,alo,ahi);
  printf("  q*eps(a_lo) >= "); if(okf) print_dir(lb,-1); else printf("(not finite)"); printf("   (outward-rounded; upper end)\n");
  printf("  q*eps(a_hi) <= "); if(okf) print_dir(ub,+1); else printf("(not finite)"); printf("   (outward-rounded; lower end)\n");
  if(!(okh&&okl)){ printf("q=%d NOT CERTIFIED: claim %s <= q eps <= %s not established (hi %s, lo %s)\n",Q,argv[5],argv[4],okh?"ok":"FAIL",okl?"ok":"FAIL"); return 1; }
  printf("q=%d CERTIFIED: every eps with %s <= q*eps <= %s\n",Q,argv[5],argv[4]);
  return 0; }
