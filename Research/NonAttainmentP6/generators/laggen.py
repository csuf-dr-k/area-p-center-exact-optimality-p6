# Exact certificate generator for a Lagrangian sub-search (runG instructions S / L / R).
# Usage: python3 -I laggen.py <halfwidth> <out.pkl> [center=ms|comp]
import sys, time, pickle, numpy as np
sys.path.insert(0,'.'); sys.path.insert(0,'../b5')
from lagleaf import *
from land import MS
H=float(sys.argv[1]); OUT=sys.argv[2]; CEN=sys.argv[3] if len(sys.argv)>3 else 'ms'; RULE=sys.argv[4] if len(sys.argv)>4 else 'mix'
c=MS.ravel() if CEN=='ms' else np.load('../loc2/competitor.npy').ravel()
root=[(int(np.floor((c[i]-H)*SC)),int(np.ceil((c[i]+H)*SC))) for i in range(12)]
HA=0.002/np.sqrt(12)
acc=[(int(np.ceil((c[i]-HA)*SC)),int(np.floor((c[i]+HA)*SC))) for i in range(12)] if CEN=='ms' else None
def inside(B,R): return all(R[i][0]<=B[i][0] and B[i][1]<=R[i][1] for i in range(12))
def overlap(B,R): return all(B[i][1]>R[i][0] and B[i][0]<R[i][1] for i in range(12))
ins=[]; st={'nodes':0,'L':0,'R':0,'S':0,'ncont':0}
def leaf_info(B):
    return try_leaf(B,info=True)
def child_score(B,q,m):
    lo=list(B); lo[q]=(B[q][0],m); hi=list(B); hi[q]=(m,B[q][1])
    s=0
    for C in (lo,hi):
        if acc is not None and inside(C,acc): s+=1; continue
        cs,inf=leaf_info(C)
        if cs: s+=1
        elif inf is not None: s+=0.5*max(0,1+inf[0]/max(1e-30,abs(inf[0]))) if False else 0
    return s
def solve(B,depth):
    st['nodes']+=1
    if acc is not None and inside(B,acc): ins.append(('R',0)); st['R']+=1; return
    cs,inf=leaf_info(B)
    if cs: ins.append(('L',cs)); st['L']+=1; st['ncont']+=len(cs); return
    # split: align with accept faces first, else widest coordinate
    q=None
    if acc is not None and overlap(B,acc):
        cand=[(B[i][1]-B[i][0],i,v) for i in range(12) for v in (acc[i][0],acc[i][1]) if B[i][0]<v<B[i][1]]
        if cand: _,q,m=max(cand)
    if q is None:
        wv=[B[i][1]-B[i][0] for i in range(12)]
        if RULE=='mix' and inf is not None:
            bnd,Gt,w=inf; T=TN/TD
            if bnd> T-0.5*float(np.abs(Gt)@w):
                tot=float(np.abs(Gt).sum()); sc=[w[i]*(abs(Gt[i])+0.05*tot) for i in range(12)]
            else: sc=wv
        elif RULE=='look':
            # lookahead: choose coordinate whose bisection yields most passing children (ties: wider)
            best=None
            for i in range(12):
                if wv[i]<2: continue
                mm=(B[i][0]+B[i][1])//2; v=(child_score(B,i,mm),wv[i])
                if best is None or v>best[0]: best=(v,i)
            sc=[0]*12; sc[best[1]]=1
        else: sc=wv
        q=max(range(12),key=lambda i:(sc[i],wv[i],-i)); m=(B[q][0]+B[q][1])//2
    if depth>200 or B[q][1]-B[q][0]<2: raise Exception('too deep')
    ins.append(('S',q//2,q%2,m)); st['S']+=1
    lo=list(B); lo[q]=(B[q][0],m); hi=list(B); hi[q]=(m,B[q][1])
    solve(lo,depth+1); solve(hi,depth+1)
t0=time.time()
sys.setrecursionlimit(10000)
solve(root,0)
print('stats',st,'time',round(time.time()-t0,1))
pickle.dump(dict(root=root,acc=acc,ins=ins,stats=st),open(OUT,'wb'))
