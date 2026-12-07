// Certificate generator for the exclusion branch-and-bound (lower bound on R6*).
// All emitted numbers are dyadic rationals k/2^30; decisions use Leff = L + 1e-9 (conservative).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
using namespace std;
typedef array<double,24> Box; // facility f: [4f]=x0,[4f+1]=x1,[4f+2]=y0,[4f+3]=y1
static double L,Leff,L2e,THR=0.02; static const double SC=1073741824.0; // 2^30
static const double ANCH[6][2]={{0,0},{1,0},{0,2.0/3},{1,2.0/3},{0.5,1.0/3},{0.5,1}};
inline double rdn(double x){return floor(x*SC)/SC;} inline double rup(double x){return ceil(x*SC)/SC;} inline double rnd(double x){return nearbyint(x*SC)/SC;}
inline long long I(double x){return (long long)llround(x*SC);}
struct P{double x,y;};
inline double gap(double a0,double a1,double b0,double b1){return max(0.0,max(a0-b1,b0-a1));}
inline double md2(const P&p,const Box&b,int f){double dx=gap(p.x,p.x,b[4*f],b[4*f+1]),dy=gap(p.y,p.y,b[4*f+2],b[4*f+3]);return dx*dx+dy*dy;}
FILE*out; long nodes=0,wits=0,cons=0,spls=0;
void critpts(const double*F, vector<P>&o){
  o.clear(); o.push_back({0,0});o.push_back({1,0});o.push_back({0,1});o.push_back({1,1});
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){double ax=F[2*i],ay=F[2*i+1],bx=F[2*j],by=F[2*j+1];double nx=2*(bx-ax),ny=2*(by-ay),c=bx*bx+by*by-ax*ax-ay*ay;
    for(int e=0;e<4;e++){ if(e<2){double xv=e; if(fabs(ny)>1e-14){double t=(c-nx*xv)/ny; if(t>=0&&t<=1) o.push_back({xv,t});}}
      else {double yv=e-2; if(fabs(nx)>1e-14){double t=(c-ny*yv)/nx; if(t>=0&&t<=1) o.push_back({t,yv});}}}}
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){double ax=F[2*i],ay=F[2*i+1],bx=F[2*j],by=F[2*j+1],cx=F[2*k],cy=F[2*k+1];
    double m11=2*(bx-ax),m12=2*(by-ay),m21=2*(cx-ax),m22=2*(cy-ay),r1=bx*bx+by*by-ax*ax-ay*ay,r2=cx*cx+cy*cy-ax*ax-ay*ay,d=m11*m22-m12*m21;
    if(fabs(d)<1e-14)continue; double px=(r1*m22-r2*m12)/d,py=(m11*r2-m21*r1)/d; if(px>=0&&px<=1&&py>=0&&py<=1) o.push_back({px,py});}
}
static const double OFF[]={1e-5,3e-5,1e-4,3e-4,1e-3,3e-3,1e-2,3e-2};
void samples(const Box&b, vector<P>&S){
  double F[12]; for(int f=0;f<6;f++){F[2*f]=(b[4*f]+b[4*f+1])/2;F[2*f+1]=(b[4*f+2]+b[4*f+3])/2;}
  vector<P> C; critpts(F,C); S.clear();
  for(int i=0;i<=20;i++)for(int j=0;j<=20;j++) S.push_back({i/20.0,j/20.0});
  for(const P&p:C){ double m=1e9; for(int f=0;f<6;f++){double dx=p.x-F[2*f],dy=p.y-F[2*f+1];m=min(m,dx*dx+dy*dy);} if(m<(L-0.03)*(L-0.03)) continue;
    S.push_back(p); for(double o:OFF) for(int k=0;k<16;k++){double a=k*M_PI/8; S.push_back({min(1.0,max(0.0,p.x+o*cos(a))),min(1.0,max(0.0,p.y+o*sin(a)))});}}
  for(P&p:S){p.x=min(1.0,max(0.0,rnd(p.x)));p.y=min(1.0,max(0.0,rnd(p.y)));}
}
void emitC(int f,const P&p,const Box&b){cons++; fprintf(out,"C %d %lld %lld %lld %lld %lld %lld\n",f,I(p.x),I(p.y),I(b[4*f]),I(b[4*f+1]),I(b[4*f+2]),I(b[4*f+3]));}
// returns after emitting the subtree for box b
void solve(Box b,int depth){
  nodes++; vector<P> S;
  for(int round=0;round<12;round++){
    samples(b,S);
    for(const P&p:S){ bool far=true; for(int f=0;f<6&&far;f++) if(md2(p,b,f)<=L2e) far=false;
      if(far){ wits++; fprintf(out,"W %lld %lld\n",I(p.x),I(p.y)); return; } }
    bool any=false;
    for(int f=0;f<6;f++){
      double best[4]={b[4*f],b[4*f+1],b[4*f+2],b[4*f+3]}; int who[4]={-1,-1,-1,-1};
      for(int s=0;s<(int)S.size();s++){ const P&p=S[s]; bool single=true; for(int g=0;g<6&&single;g++) if(g!=f && md2(p,b,g)<=L2e) single=false;
        if(!single) continue;
        double dym=gap(p.y,p.y,b[4*f+2],b[4*f+3]), dxm=gap(p.x,p.x,b[4*f],b[4*f+1]);
        if(dym*dym>=L2e||dxm*dxm>=L2e) continue; // would be exclusion (handled above) 
        double rx=sqrt(L2e-dym*dym), ry=sqrt(L2e-dxm*dxm);
        double nx0=rdn(p.x-rx), nx1=rup(p.x+rx), ny0=rdn(p.y-ry), ny1=rup(p.y+ry);
        if(nx0>best[0]){best[0]=nx0;who[0]=s;} if(nx1<best[1]){best[1]=nx1;who[1]=s;}
        if(ny0>best[2]){best[2]=ny0;who[2]=s;} if(ny1<best[3]){best[3]=ny1;who[3]=s;}
      }
      double wx=b[4*f+1]-b[4*f], wy=b[4*f+3]-b[4*f+2];
      for(int d=0;d<4;d++){ if(who[d]<0) continue; double w=(d<2)?wx:wy; double imp=fabs(best[d]-b[4*f+d]); if(imp<max(1e-7,THR*w)) continue;
        // verify recomputed bound with this point (it is the best for this direction)
        b[4*f+d]=best[d];
        if(b[4*f]>b[4*f+1]||b[4*f+2]>b[4*f+3]){ // empty box: emit contraction then any witness? empty means facility cannot be placed: use contraction to empty then the point itself is a witness
          // record contraction; then emit W at same point (all far) is not guaranteed; instead emit contraction producing an empty box and an X leaf
          emitC(f,S[who[d]],b); fprintf(out,"E %d\n",f); return; }
        emitC(f,S[who[d]],b); any=true; }
    }
    if(!any) break;
  }
  // split widest coordinate among facilities near the worst point of the center configuration
  int bf=0,ba=0; double bw=-1;
  for(int f=0;f<6;f++) for(int a=0;a<2;a++){double w=b[4*f+2*a+1]-b[4*f+2*a]; if(w>bw){bw=w;bf=f;ba=a;}}
  if(depth>200||bw<1e-9){fprintf(stderr,"FAIL depth %d\n",depth); exit(2);}
  double m=rnd((b[4*bf+2*ba]+b[4*bf+2*ba+1])/2);
  spls++; fprintf(out,"S %d %d %lld\n",bf,ba,I(m));
  Box b1=b,b2=b; b1[4*bf+2*ba+1]=m; b2[4*bf+2*ba]=m;
  solve(b1,depth+1); solve(b2,depth+1);
}
int main(int argc,char**argv){
  long num=atol(argv[1]), den=atol(argv[2]); if(argc>4) THR=atof(argv[4]); L=(double)num/den; Leff=L+1e-9; L2e=Leff*Leff; out=fopen(argv[3],"w");
  Box b; for(int k=0;k<6;k++){ // root box = rootBox L k as in Lean (exact rationals computed there); here dyadic-outward approximations not needed: we emit nothing for root
    b[4*k]=rdn(max(0.0,ANCH[k][0]-L)); b[4*k+1]=rup(min(1.0,ANCH[k][0]+L)); b[4*k+2]=rdn(max(0.0,ANCH[k][1]-L)); b[4*k+3]=rup(min(1.0,ANCH[k][1]+L));}
  solve(b,0); fclose(out);
  printf("nodes=%ld wits=%ld cons=%ld spls=%ld\n",nodes,wits,cons,spls);
}
