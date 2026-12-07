// Hybrid localization prototype: point-witness/contraction engine (as genlb2) at threshold Rt,
// with deferral of boxes inside sup-boxes around given configurations (to be resolved by Lagrangian leaves).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
typedef array<double,24> Box;
static double L,Leff,L2e,THR=0.02; static const double SC=1073741824.0;
static const double ANCH[6][2]={{0,0},{1,0},{0,2.0/3},{1,2.0/3},{0.5,1.0/3},{0.5,1}};
inline double rdn(double x){return floor(x*SC)/SC;} inline double rup(double x){return ceil(x*SC)/SC;} inline double rnd(double x){return nearbyint(x*SC)/SC;}
struct P{double x,y;};
inline double gap(double a0,double a1,double b0,double b1){return max(0.0,max(a0-b1,b0-a1));}
inline double md2(const P&p,const Box&b,int f){double dx=gap(p.x,p.x,b[4*f],b[4*f+1]),dy=gap(p.y,p.y,b[4*f+2],b[4*f+3]);return dx*dx+dy*dy;}
long nodes=0,wits=0,cons=0,spls=0,defM=0,defC=0,maxdep=0; double NODECAP=5e7;
struct Def{char t; double c[12]; double h;}; vector<Def> defs;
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
// coordinate index i (0..11): facility i/2, axis i%2 -> box entries [4f+2a],[4f+2a+1]
inline double lo(const Box&b,int i){return b[4*(i/2)+2*(i%2)];} inline double hi(const Box&b,int i){return b[4*(i/2)+2*(i%2)+1];}
int deferType(const Box&b, int&cutI, double&cutV){ // 1 = inside MS deferral, 2 = inside competitor deferral, 0 = none; cut suggestion if overlapping
  cutI=-1; double bestw=-1;
  for(const Def&d:defs){ bool inside=true, overlap=true;
    for(int i=0;i<12;i++){ double a=d.c[i]-d.h, c=d.c[i]+d.h; if(lo(b,i)<a-1e-15||hi(b,i)>c+1e-15) inside=false; if(hi(b,i)<=a||lo(b,i)>=c) overlap=false; }
    if(inside) return d.t=='M'?1:2;
    if(overlap) for(int i=0;i<12;i++){ double a=d.c[i]-d.h, c=d.c[i]+d.h; double w=hi(b,i)-lo(b,i);
      if(lo(b,i)<a&&a<hi(b,i)&&w>bestw){bestw=w;cutI=i;cutV=a;} if(lo(b,i)<c&&c<hi(b,i)&&w>bestw){bestw=w;cutI=i;cutV=c;} }
  }
  return 0;
}
void solve(Box b,int depth){
  nodes++; if(depth>maxdep) maxdep=depth; if(nodes>NODECAP){printf("CAP nodes=%ld wits=%ld cons=%ld spls=%ld defM=%ld defC=%ld\n",nodes,wits,cons,spls,defM,defC);exit(3);}
  if(nodes%2000000==0){fprintf(stderr,"progress nodes=%ld wits=%ld cons=%ld spls=%ld defM=%ld defC=%ld maxdep=%ld\n",nodes,wits,cons,spls,defM,defC,maxdep);}
  int cutI; double cutV; int dt=deferType(b,cutI,cutV);
  if(dt==1){defM++;return;} if(dt==2){defC++;return;}
  vector<P> S;
  for(int round=0;round<12;round++){
    samples(b,S);
    for(const P&p:S){ bool far=true; for(int f=0;f<6&&far;f++) if(md2(p,b,f)<=L2e) far=false;
      if(far){ wits++; return; } }
    bool any=false;
    for(int f=0;f<6;f++){
      double best[4]={b[4*f],b[4*f+1],b[4*f+2],b[4*f+3]}; int who[4]={-1,-1,-1,-1};
      for(int s=0;s<(int)S.size();s++){ const P&p=S[s]; bool single=true; for(int g=0;g<6&&single;g++) if(g!=f && md2(p,b,g)<=L2e) single=false;
        if(!single) continue;
        double dym=gap(p.y,p.y,b[4*f+2],b[4*f+3]), dxm=gap(p.x,p.x,b[4*f],b[4*f+1]);
        if(dym*dym>=L2e||dxm*dxm>=L2e) continue;
        double rx=sqrt(L2e-dym*dym), ry=sqrt(L2e-dxm*dxm);
        double nx0=rdn(p.x-rx), nx1=rup(p.x+rx), ny0=rdn(p.y-ry), ny1=rup(p.y+ry);
        if(nx0>best[0]){best[0]=nx0;who[0]=s;} if(nx1<best[1]){best[1]=nx1;who[1]=s;}
        if(ny0>best[2]){best[2]=ny0;who[2]=s;} if(ny1<best[3]){best[3]=ny1;who[3]=s;}
      }
      double wx=b[4*f+1]-b[4*f], wy=b[4*f+3]-b[4*f+2];
      for(int d=0;d<4;d++){ if(who[d]<0) continue; double w=(d<2)?wx:wy; double imp=fabs(best[d]-b[4*f+d]); if(imp<max(1e-7,THR*w)) continue;
        b[4*f+d]=best[d];
        if(b[4*f]>b[4*f+1]||b[4*f+2]>b[4*f+3]){ cons++; return; }
        cons++; any=true; }
    }
    if(!any) break;
    dt=deferType(b,cutI,cutV); if(dt==1){defM++;return;} if(dt==2){defC++;return;}
  }
  int bf=0,ba=0; double m;
  dt=deferType(b,cutI,cutV);
  if(cutI>=0){ bf=cutI/2; ba=cutI%2; m=cutV; }
  else { double bw=-1; for(int f=0;f<6;f++) for(int a=0;a<2;a++){double w=b[4*f+2*a+1]-b[4*f+2*a]; if(w>bw){bw=w;bf=f;ba=a;}}
    if(depth>400||bw<1e-9){fprintf(stderr,"FAIL depth %d\n",depth); printf("FAIL\n"); exit(2);}
    m=rnd((b[4*bf+2*ba]+b[4*bf+2*ba+1])/2); }
  spls++;
  Box b1=b,b2=b; b1[4*bf+2*ba+1]=m; b2[4*bf+2*ba]=m;
  solve(b1,depth+1); solve(b2,depth+1);
}
int main(int argc,char**argv){
  // usage: genloc Rt deferfile hM hC [THR] [nodecap]
  L=atof(argv[1]); Leff=L+1e-9; L2e=Leff*Leff; double hM=atof(argv[3]), hC=atof(argv[4]); if(argc>5) THR=atof(argv[5]); if(argc>6) NODECAP=atof(argv[6]);
  FILE*df=fopen(argv[2],"r"); char t; Def d; while(fscanf(df," %c",&t)==1){ d.t=t; for(int i=0;i<12;i++) fscanf(df,"%lf",&d.c[i]); d.h=(t=='M')?hM:hC; if(d.h>0) defs.push_back(d);} fclose(df);
  Box b; for(int k=0;k<6;k++){ b[4*k]=rdn(max(0.0,ANCH[k][0]-L)); b[4*k+1]=rup(min(1.0,ANCH[k][0]+L)); b[4*k+2]=rdn(max(0.0,ANCH[k][1]-L)); b[4*k+3]=rup(min(1.0,ANCH[k][1]+L));}
  solve(b,0);
  printf("DONE nodes=%ld wits=%ld cons=%ld spls=%ld defM=%ld defC=%ld maxdep=%ld\n",nodes,wits,cons,spls,defM,defC,maxdep);
}
