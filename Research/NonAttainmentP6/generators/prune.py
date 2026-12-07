# Greedy removal of unnecessary contractions before terminal instructions (exact re-check).
# Usage: python3 -I prune.py RUN_IN RUN_OUT NPROC
import sys, os, pickle
sys.setrecursionlimit(1000000)
sys.path.insert(0,'.'); sys.path.insert(0,'../lag')
from exact import *
import lagleaf
from multiprocessing import Pool
RIN,ROUT,NP=sys.argv[1],sys.argv[2],int(sys.argv[3])
meta=pickle.load(open(os.path.join(RIN,'meta.pkl'),'rb')); ACC=[[tuple(b) for b in A] for A in meta['acc']]
def cvalid(B,I):
    _,i,px,py,nb=I; return inQN(px,py) and othersFar(B,i,px,py) and conValid(B[i],px,py,nb)
def term_ok(B,I):
    t=I[0]
    if t=='W': return inQN(I[1],I[2]) and allFar(B,I[1],I[2])
    if t=='E': return emptyN(B[I[1]])
    if t=='N': return ancFar(I[1],B[I[1]])
    if t=='R': return boxSub(B,ACC[I[1]])
    if t=='L': return lagleaf.leafOK(Tn,Td,toC(B),I[1])[0]
    return True   # 'SEG' placeholder: box must be unchanged -> handled by caller
def replay(B0,cs):
    B=list(B0)
    for I in cs:
        if not cvalid(B,I): return None
        B[I[1]]=tuple(I[4])
    return B
def prune_task(fn):
    r=pickle.load(open(os.path.join(RIN,fn),'rb'))
    ins=r['ins']; out=[]; pos=[0]; saved=[0]
    def node(B):
        start=len(out); B0=list(B); pre=[]
        while True:
            I=ins[pos[0]]; pos[0]+=1
            if I[0]=='C': pre.append(I); B[I[1]]=tuple(I[4]); continue
            if I[0] in ('W','E','N','R','L'):
                keep=pre[:]
                for j in reversed(range(len(keep))):
                    cand=keep[:j]+keep[j+1:]
                    Bf=replay(B0,cand)
                    if Bf is not None and term_ok(Bf,I): keep=cand
                assert term_ok(replay(B0,keep),I)
                saved[0]+=len(pre)-len(keep)
                out.extend(keep); out.append(I); return
            # split or placeholder: keep contractions as they are
            out.extend(pre); out.append(I)
            if I[0]=='S':
                _,i,ax,m=I; b=B[i]
                lo=(b[0],b[1],b[2],m) if ax else (b[0],m,b[2],b[3]); up=(b[0],b[1],m,b[3]) if ax else (m,b[1],b[2],b[3])
                B1=list(B); B1[i]=lo; B2=list(B); B2[i]=up
                node(B1); node(B2)
            return
    node([tuple(b) for b in r['box']])
    assert pos[0]==len(ins)
    r2=dict(r); r2['ins']=out
    pickle.dump(r2,open(os.path.join(ROUT,fn),'wb'))
    return len(ins),len(out),saved[0]
if __name__=='__main__':
    os.makedirs(ROUT,exist_ok=True)
    import shutil; shutil.copy(os.path.join(RIN,'meta.pkl'),os.path.join(ROUT,'meta.pkl'))
    fns=sorted(f for f in os.listdir(RIN) if f.startswith('task') and f.endswith('.pkl'))
    a=b=0
    with Pool(NP) as P:
        for k,(n0,n1,s) in enumerate(P.imap_unordered(prune_task,fns)):
            a+=n0; b+=n1
            if k%200==0: print(k,len(fns),a,b); sys.stdout.flush()
    print('PRUNED',len(fns),'instructions',a,'->',b)
