/* MO 293913 odd q: p-space scan (C port of scan.py / ml/scan.ml). NUMERICAL GRID SCAN, NOT A PROOF: finite grids,
   a finite bracket for log(lam), and the feasible boundary case min p = eps is skipped (treated as infeasible).
   Psi(p) = H(p) + inf_lam [log sum_i e^{-lam p_i} + lam eps]; two-type (k,q-k) 1-D grid + golden refine,
   three-type (n1,1,n3) 2-D grid.  usage: scan q G N1 N2 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
static double phi(double t){ return t>0 ? -t*log(t) : 0.0; }
static double psi(int n,const double*v,const double*mu,double eps){
  double pmin=INFINITY; for(int i=0;i<n;i++){ if(v[i]<0) return -INFINITY; if(v[i]<pmin) pmin=v[i]; }
  if(pmin>=eps) return -INFINITY;
  double lo=-30,hi=25;
  for(int it=0;it<90;it++){ double mid=0.5*(lo+hi),lam=exp(mid),z=0,w=0;
    for(int i=0;i<n;i++){ double e=exp(-lam*(v[i]-pmin)); z+=mu[i]*e; w+=mu[i]*v[i]*e; }
    if(w/z-eps>0) lo=mid; else hi=mid; }
  double lam=exp(0.5*(lo+hi)),z=0,h=0;
  for(int i=0;i<n;i++){ z+=mu[i]*exp(-lam*(v[i]-pmin)); h+=mu[i]*phi(v[i]); }
  return h+log(z)-lam*pmin+lam*eps;
}
static int Q,K; static double EPS;
static double f2(double x){ double v[2]={x,(1-K*x)/(Q-K)}, mu[2]={K,Q-K}; return psi(2,v,mu,EPS); }
static double golden(double a,double b){ double gr=(sqrt(5.)-1)/2,c=b-gr*(b-a),d=a+gr*(b-a),fc=f2(c),fd=f2(d);
  for(int i=0;i<200;i++){ if(fc>fd){ b=d; d=c; fd=fc; c=b-gr*(b-a); fc=f2(c);} else { a=c; c=d; fc=fd; d=a+gr*(b-a); fd=f2(d);} }
  return fc>fd?fc:fd; }
static double two(int q,int k,double eps,int n1){ Q=q;K=k;EPS=eps; double best=-INFINITY,h=1.0/k/n1; int bi=1;
  for(int i=1;i<n1;i++){ double v=f2(i*h); if(v>best){best=v;bi=i;} }
  double x=bi*h, a=fmax(x-h,1e-15), b=fmin(x+h,1.0/k-1e-15), g=golden(a,b); return g>best?g:best; }
int main(int argc,char**argv){
  int q=atoi(argv[1]),G=atoi(argv[2]),n1=atoi(argv[3]),n2=atoi(argv[4]);
  clock_t t0=clock();
  for(int jj=1;jj<G;jj++){ double eps=(double)jj/(G*q), tw[64], v2=-INFINITY; int kb=0;
    for(int k=1;k<q;k++){ tw[k]=two(q,k,eps,n1); if(tw[k]>v2){v2=tw[k];kb=k;} }
    double b3=-INFINITY,b3s=-INFINITY;
    for(int a=1;a<=q-2;a++){ int c=q-1-a; if(c<a) continue;
      for(int i=1;i<=n2;i++) for(int j=1;j<=n2;j++){
        double x1=(double)i/n2/a, x2=(double)j/n2, x3=(1-a*x1-x2)/c; if(x3<0) continue;
        double v[3]={x1,x2,x3}, mu[3]={a,1,c}, val=psi(3,v,mu,eps);
        if(val>b3) b3=val;
        double sep=fmin(fabs(x1-x2),fmin(fabs(x2-x3),fabs(x1-x3)));
        if(sep>=1e-3 && val>b3s) b3s=val; } }
    printf("q=%d eps*q=%d/%d V2=%.13f kbest=%d gaps=[",q,jj,G,v2,kb);
    for(int k=1;k<q;k++) printf("%s%.2e",k>1?",":"",tw[k]-v2);
    printf("] three_any-V2=%.2e three_sep-V2=%.2e\n",b3-v2,b3s-v2); fflush(stdout); }
  printf("cpu %.1fs\n",(double)(clock()-t0)/CLOCKS_PER_SEC); return 0; }
