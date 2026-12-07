# Exact production generator for the global localization certificate (runG instructions).
# Float heuristics choose candidates; every emitted instruction is verified exactly (exact.py, lagleaf.py).
import sys, time, pickle, itertools, numpy as np
from fractions import Fraction as Q
sys.path.insert(0,'.'); sys.path.insert(0,'../lag'); sys.path.insert(0,'../b5')
from exact import *
import lagleaf
from multiprocessing import Pool
FR=[(Q(28328988727,200000000000),Q(736989415317,1000000000000)),(Q(459782702529,1000000000000),Q(379492589569,500000000000)),
    (Q(818137758893,1000000000000),Q(763010584683,1000000000000)),(Q(171671011273,200000000000),Q(263010584683,1000000000000)),
    (Q(540217297471,1000000000000),Q(120507410431,500000000000)),(Q(181862241107,1000000000000),Q(236989415317,1000000000000))]
ANCQ=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(2,3)),(Q(1),Q(2,3)),(Q(1,2),Q(1,3)),(Q(1,2),Q(1))]
RT=Q(Ln,Ld)
def symmQ(b,p):
    sw,fx,fy=b; X=p[1] if sw else p[0]; Y=p[0] if sw else p[1]
    return ((1-X) if fx else X, (1-Y) if fy else Y)
def images():
    out=[]
    for b in itertools.product([0,1],repeat=3):
        P=[symmQ(b,p) for p in FR]
        for perm in itertools.permutations(range(6)):
            G=[P[perm[i]] for i in range(6)]
            if all((G[i][0]-ANCQ[i][0])**2+(G[i][1]-ANCQ[i][1])**2<=RT*RT for i in range(6)):
                if not any(all(G[i]==u[2][i] for i in range(6)) for u in out): out.append((b,perm,G))
    return out
IMG=images()
HA=Q(577,1000000)   # 12*HA^2 < (1/500)^2
import math
def fl(q): return q.numerator*SC//q.denominator           # floor(SC*q)
def ce(q): return -((-q.numerator*SC)//q.denominator)     # ceil(SC*q)
ACC=[[(ce(G[f][0]-HA),fl(G[f][0]+HA),ce(G[f][1]-HA),fl(G[f][1]+HA)) for f in range(6)] for _,_,G in IMG]
ROOT=[(fl(max(Q(0),a[0]-RT)),ce(min(Q(1),a[0]+RT)),fl(max(Q(0),a[1]-RT)),ce(min(Q(1),a[1]+RT))) for a in ANCQ]
# ---------- float heuristics (from the prototype) ----------
RT2f=Ln/Ld; Tf=RT2f**2; L2e=Tf*(1+1e-9)
OFF=[1e-5,3e-5,1e-4,3e-4,1e-3,3e-3,1e-2,3e-2]
ANGS=np.c_[np.cos(np.arange(16)*np.pi/8),np.sin(np.arange(16)*np.pi/8)]
GRID=np.array([(i/20,j/20) for i in range(21) for j in range(21)])
def vertsF(F):
    out=[(0,0),(1,0),(0,1),(1,1)]
    for i in range(6):
        for j in range(i+1,6):
            (x1,y1),(x2,y2)=F[i],F[j]; nx=2*(x2-x1); ny=2*(y2-y1); c=x2*x2+y2*y2-x1*x1-y1*y1
            for xv in (0,1):
                if abs(ny)>1e-14:
                    t=(c-nx*xv)/ny
                    if 0<=t<=1: out.append((xv,t))
            for yv in (0,1):
                if abs(nx)>1e-14:
                    t=(c-ny*yv)/nx
                    if 0<=t<=1: out.append((t,yv))
            for k in range(j+1,6):
                (x3,y3)=F[k]; m=np.array([[x2-x1,y2-y1],[x3-x1,y3-y1]])*2; r=np.array([x2*x2+y2*y2-x1*x1-y1*y1,x3*x3+y3*y3-x1*x1-y1*y1])
                d=np.linalg.det(m)
                if abs(d)>1e-14:
                    p=np.linalg.solve(m,r)
                    if 0<=p[0]<=1 and 0<=p[1]<=1: out.append(tuple(p))
    return np.array(out)
def samplesF(B):
    F=np.array([((b[0]+b[1])/2/SC,(b[2]+b[3])/2/SC) for b in B]); V=vertsF(F)
    d=np.sqrt(((V[:,None,:]-F[None])**2).sum(2)).min(1); V=V[d>RT2f-0.03]
    pts=[GRID,V]+[(V[:,None,:]+o*ANGS[None]).reshape(-1,2) for o in OFF]
    P=np.clip(np.vstack(pts),0,1)
    return np.unique(np.round(P*SC).astype(np.int64),axis=0)   # dyadic integer points
def md2F(P,b):
    dx=np.maximum(0,np.maximum(b[0]-P[:,0],P[:,0]-b[1])).astype(float); dy=np.maximum(0,np.maximum(b[2]-P[:,1],P[:,1]-b[3])).astype(float)
    return (dx*dx+dy*dy)/SC/SC
# ---------- per-node exact tests ----------
def test_N(B):
    for k in range(6):
        if ancFar(k,B[k]): return ('N',k)
def test_R(B):
    for j,A in enumerate(ACC):
        if boxSub(B,A): return ('R',j)
def test_W(B,P,Dm):
    cand=np.where((Dm>L2e).all(1))[0]
    for c in cand[:20]:
        px,py=int(P[c,0]),int(P[c,1])
        if inQN(px,py) and allFar(B,px,py): return ('W',px,py)
def contract(B,P,Dm,ins):
    """one round of contractions; returns (B, changed, emptied)"""
    close=Dm<=L2e; single=close.sum(1)==1; changed=False
    B=list(B)
    for f in range(6):
        idx=np.where(single & close[:,f])[0]
        if len(idx)==0: continue
        b=B[f]; best=list(b); who=[None]*4
        for s in idx:
            px,py=int(P[s,0]),int(P[s,1])
            x,y=px/SC,py/SC
            dym=max(0,b[2]/SC-y,y-b[3]/SC); dxm=max(0,b[0]/SC-x,x-b[1]/SC)
            if dym*dym>=L2e or dxm*dxm>=L2e: continue
            rx=math.sqrt(L2e-dym*dym); ry=math.sqrt(L2e-dxm*dxm)
            c=[math.floor((x-rx)*SC),math.ceil((x+rx)*SC),math.floor((y-ry)*SC),math.ceil((y+ry)*SC)]
            if c[0]>best[0]: best[0]=c[0]; who[0]=(px,py)
            if c[1]<best[1]: best[1]=c[1]; who[1]=(px,py)
            if c[2]>best[2]: best[2]=c[2]; who[2]=(px,py)
            if c[3]<best[3]: best[3]=c[3]; who[3]=(px,py)
        for dside in range(4):
            if who[dside] is None: continue
            w=(b[1]-b[0]) if dside<2 else (b[3]-b[2])
            if abs(best[dside]-b[dside])<max(100,0.05*w): continue
            nb=list(B[f]); nb[dside]=best[dside]; nb=tuple(nb)
            px,py=who[dside]
            if inQN(px,py) and othersFar(B,f,px,py) and conValid(B[f],px,py,nb):
                ins.append(('C',f,px,py,nb)); B[f]=nb; changed=True
                if emptyN(nb): ins.append(('E',f)); return B,changed,True
    return B,changed,False
def test_L(B):
    C=toC(B); cs=lagleaf.try_leaf(C)
    if cs: return ('L',cs)
def close_node(B):
    """try to close a node; returns (instructions, closed?, final box)"""
    ins=[]
    for rnd in range(12):
        r=test_N(B) or test_R(B)
        if r: ins.append(r); return ins,True,B
        P=samplesF(B); Dm=np.stack([md2F(P,B[f]) for f in range(6)],1)
        r=test_W(B,P,Dm)
        if r: ins.append(r); return ins,True,B
        B,ch,emp=contract(B,P,Dm,ins)
        if emp: return ins,True,B
        if not ch: break
    w=max(max(b[1]-b[0],b[3]-b[2]) for b in B)/SC
    if w<0.08:
        r=test_L(B)
        if r: ins.append(r); return ins,True,B
    return ins,False,B
def quick_closes(B):
    """float-cheap check whether a box would close (used for lookahead)"""
    ins,ok,_=close_node(B); return ok
def split_choice(B):
    best=None
    for f in range(6):
        for a in range(2):
            lo,hi=(B[f][0],B[f][1]) if a==0 else (B[f][2],B[f][3])
            if hi-lo<2: continue
            m=(lo+hi)//2
            b1=list(B); b2=list(B)
            if a==0: b1[f]=(lo,m,B[f][2],B[f][3]); b2[f]=(m,hi,B[f][2],B[f][3])
            else: b1[f]=(B[f][0],B[f][1],lo,m); b2[f]=(B[f][0],B[f][1],m,hi)
            sc=int(quick_closes(b1))+int(quick_closes(b2))
            key=(sc,hi-lo)
            if best is None or key>best[0]: best=(key,f,a,m,b1,b2)
    return best
def face_cut(B):
    """if B straddles an acceptance box, cut along one of its faces (widest coordinate first)"""
    for A in ACC:
        if all(B[f][1]>A[f][0] and B[f][0]<A[f][1] and B[f][3]>A[f][2] and B[f][2]<A[f][3] for f in range(6)):
            cand=[]
            for f in range(6):
                for a in range(2):
                    lo,hi=(B[f][0],B[f][1]) if a==0 else (B[f][2],B[f][3])
                    for v in ((A[f][0],A[f][1]) if a==0 else (A[f][2],A[f][3])):
                        if lo<v<hi: cand.append((hi-lo,f,a,v))
            if cand:
                _,f,a,m=max(cand)
                lo,hi=(B[f][0],B[f][1]) if a==0 else (B[f][2],B[f][3])
                b1=list(B); b2=list(B)
                if a==0: b1[f]=(lo,m,B[f][2],B[f][3]); b2[f]=(m,hi,B[f][2],B[f][3])
                else: b1[f]=(B[f][0],B[f][1],lo,m); b2[f]=(B[f][0],B[f][1],m,hi)
                return f,a,m,b1,b2
    return None
def solve(B,ins,st,depth=0):
    st['nodes']+=1
    pre,ok,B=close_node(B); ins.extend(pre)
    for I in pre: st[I[0]]=st.get(I[0],0)+1
    if ok: return
    if depth>300: raise Exception('too deep')
    fc=face_cut(B)
    if fc is not None: f,a,m,b1,b2=fc
    else: _,f,a,m,b1,b2=split_choice(B)
    ins.append(('S',f,a,m)); st['S']=st.get('S',0)+1
    solve(b1,ins,st,depth+1); solve(b2,ins,st,depth+1)
def run_sub(args):
    k,B=args; ins=[]; st={'nodes':0}; t0=time.time()
    sys.setrecursionlimit(20000)
    solve(B,ins,st); st['time']=round(time.time()-t0,1)
    return k,B,ins,st
def frontier(depth):
    fr=[(ROOT,[])]   # (box, path of split instructions)
    skel=[]
    def rec(B,d):
        if d==depth: skel.append(('SEG',len(segs))); segs.append(B); return
        f,a=max(((f,a) for f in range(6) for a in range(2)),key=lambda t:(B[t[0]][1]-B[t[0]][0]) if t[1]==0 else (B[t[0]][3]-B[t[0]][2]))
        lo,hi=(B[f][0],B[f][1]) if a==0 else (B[f][2],B[f][3]); m=(lo+hi)//2
        b1=list(B); b2=list(B)
        if a==0: b1[f]=(lo,m,B[f][2],B[f][3]); b2[f]=(m,hi,B[f][2],B[f][3])
        else: b1[f]=(B[f][0],B[f][1],lo,m); b2[f]=(B[f][0],B[f][1],m,hi)
        skel.append(('S',f,a,m)); rec(b1,d+1); rec(b2,d+1)
    segs=[]; rec(ROOT,0)
    return skel,segs
if __name__=='__main__':
    depth=int(sys.argv[1]); nproc=int(sys.argv[2]); out=sys.argv[3]
    print('images',len(IMG),'accept boxes',len(ACC)); sys.stdout.flush()
    skel,segs=frontier(depth); print('segments',len(segs)); sys.stdout.flush()
    res={}; t0=time.time(); tot={}
    with Pool(nproc) as P:
        for i,(k,B,ins,st) in enumerate(P.imap_unordered(run_sub,list(enumerate(segs)))):
            res[k]=(B,ins,st)
            for kk,v in st.items(): tot[kk]=tot.get(kk,0)+v
            if i%16==0: print(i,{k:round(v,1) for k,v in tot.items()},round(time.time()-t0)); sys.stdout.flush()
    pickle.dump(dict(root=ROOT,acc=ACC,img=[(b,p) for b,p,_ in IMG],skel=skel,segs=[res[k] for k in range(len(segs))]),open(out,'wb'))
    print('TOTAL',tot,round(time.time()-t0))
