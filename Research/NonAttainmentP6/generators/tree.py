from fractions import Fraction as Q
import sys
sys.setrecursionlimit(10000)
# high-precision M-S values
a=Q('0.141644943635410191531986244192447647822301')
u=Q('0.736989415317136632942717051028843732331237')
c=Q('0.818137758893326355271338753422097856287086')
v=Q('0.758985179138221360905594796646270180309341')
Rms=0.298727062236919158767304868374556989962597
FMS=[(a,u),(a+c-Q(1,2),v),(c,Q(3,2)-u),(1-a,1-u),(Q(3,2)-a-c,1-v),(1-c,u-Q(1,2))]
A=[(0,1),(2*a,1),(2*c-1,1),(1,1),(1,0),(1-2*a,0),(2-2*c,0),(0,0),(0,2*u-1),(1,2-2*u),(Q(1,2)-a,Q(1,2)+u-v),(Q(1,2)+a,Q(1,2)+v-u)]
DEN=10**6
def rnd(q): return Q(round(q*DEN),DEN)
M=[(rnd(x),rnd(y)) for x,y in FMS]
EPS=Q(int(sys.argv[1]) if len(sys.argv)>1 else 1, 10000)   # box half-width
RLO=Q(597,2000); RHI=Q(747,2500)
RLO2=RLO*RLO; RHI2=RHI*RHI
KAPPA=Q(1,20)
d=[(0,1),(2,-1),(1,0),(0,-1),(-1,0),(-1,0)]
sigma=[0,0,1,2,3,3,4,5,5,2,1,1]
act=[{0},{0,1},{1,2},{2},{3},{3,4},{4,5},{5},{0,5},{2,3},{1,4,5},{1,2,4}]
w=[(0,0),(-1,0),(-1,0),(0,0),(0,0),(1,0),(1,0),(0,0),(0,-1),(0,1),(0,1),(-2,1)]
def box(i,eps): x,y=M[i]; return (x-eps,x+eps,y-eps,y+eps)
def maxsq(r,b):
    x0,x1,y0,y1=r; b0,b1,c0,c1=b
    dx=max(x1-b0,b1-x0); dy=max(y1-c0,c1-y0)
    return dx*dx+dy*dy
def minsq(r,b):
    x0,x1,y0,y1=r; b0,b1,c0,c1=b
    dx=max(0,x0-b1,b0-x1); dy=max(0,y0-c1,c0-y1)
    return dx*dx+dy*dy
def mindot(wv,r,b):
    # min over x in r, f in b of wv.(x-f)
    x0,x1,y0,y1=r; b0,b1,c0,c1=b
    s=0
    s+= wv[0]*(x0-b1) if wv[0]>=0 else wv[0]*(x1-b0)
    s+= wv[1]*(y0-c1) if wv[1]>=0 else wv[1]*(y1-c0)
    return s
def inward(wv,r):
    x0,x1,y0,y1=r
    ok=True
    if wv[0]<0: ok&= x0>0
    if wv[0]>0: ok&= x1<1
    if wv[1]<0: ok&= y0>0
    if wv[1]>0: ok&= y1<1
    return ok
def contact_ok(k,r,eps):
    s=sigma[k]
    if not inward(w[k],r): return False
    for j in range(6):
        b=box(j,eps)
        if j==s:
            if mindot(d[s],r,b)<KAPPA: return False
        elif j in act[k]:
            if mindot(w[k],r,b)<=0: return False
        else:
            if minsq(r,b)<=RHI2: return False
    return True
stats={'S':0,'C':0,'N':0,'fail':[]}
def build(r,depth,mode,eps,maxdepth):
    x0,x1,y0,y1=r
    if mode=='A':
        cx=(x0+x1)/2; cy=(y0+y1)/2
        for k in range(12):
            if abs(float(cx-A[k][0]))<0.05 and abs(float(cy-A[k][1]))<0.05 and contact_ok(k,r,eps):
                stats['C']+=1; return ('C',k)
        for i in range(6):
            if maxsq(r,box(i,eps))<RLO2: stats['S']+=1; return ('S',i)
    else:
        for i in range(6):
            if maxsq(r,(M[i][0],M[i][0],M[i][1],M[i][1]))<RHI2: stats['S']+=1; return ('S',i)
    if depth>=maxdepth:
        stats['fail'].append((float(x0),float(y0),float(x1-x0))); return ('F',)
    mx=(x0+x1)/2; my=(y0+y1)/2
    stats['N']+=1
    return ('N',build((x0,mx,y0,my),depth+1,mode,eps,maxdepth),build((mx,x1,y0,my),depth+1,mode,eps,maxdepth),
                 build((x0,mx,my,y1),depth+1,mode,eps,maxdepth),build((mx,x1,my,y1),depth+1,mode,eps,maxdepth))
if __name__=='__main__':
    mode=sys.argv[2] if len(sys.argv)>2 else 'A'
    md=int(sys.argv[3]) if len(sys.argv)>3 else 14
    t=build((Q(0),Q(1),Q(0),Q(1)),0,mode,EPS,md)
    print('mode',mode,'eps',EPS,stats['S'],stats['C'],stats['N'],'fails',len(stats['fail']),stats['fail'][:10])
    print('M',[(str(x),str(y)) for x,y in M])
    import pickle; pickle.dump(t,open(f'tree_{mode}.pkl','wb'))
