# Node-level hybrid prototype (floats; feasibility only): anchor test, accept box, point witness W,
# contraction C, Lagrangian leaf L, split (mix rule).  Parallel over a frontier.
import sys, time, numpy as np
MY=sys.argv[1:]
sys.argv=[sys.argv[0],'0.001','0.002','wide','box']
exec(open('lagglob.py').read().split("if __name__=='__main__':")[0])
from land import MS
L2e=T*(1+1e-9)
OFF=[1e-5,3e-5,1e-4,3e-4,1e-3,3e-3,1e-2,3e-2]
ANGS=np.c_[np.cos(np.arange(16)*np.pi/8),np.sin(np.arange(16)*np.pi/8)]
GRID=np.array([(i/20,j/20) for i in range(21) for j in range(21)])
def vertices(F):
    out=[(0,0),(1,0),(0,1),(1,1)]
    for kind,S,bd in CT:
        if kind=='c': continue
        p=vert(kind,S,bd,F)
        if p is not None and 0<=p[0]<=1 and 0<=p[1]<=1: out.append(tuple(p))
    return np.array(out)
def md2(P,lo,hi,f):  # squared distance from points P (n,2) to facility box f
    dx=np.maximum(0,np.maximum(lo[2*f]-P[:,0],P[:,0]-hi[2*f])); dy=np.maximum(0,np.maximum(lo[2*f+1]-P[:,1],P[:,1]-hi[2*f+1]))
    return dx*dx+dy*dy
def samples(lo,hi):
    F=((lo+hi)/2).reshape(6,2); V=vertices(F)
    d=np.sqrt(((V[:,None,:]-F[None])**2).sum(2)).min(1); V=V[d>RT2-0.03]
    pts=[GRID,V]
    for o in OFF: pts.append((V[:,None,:]+o*ANGS[None]).reshape(-1,2))
    return np.clip(np.vstack(pts),0,1)
def wc(lo,hi):
    """returns 'W' if excluded by a witness, 'E' if a box emptied, else (lo,hi) after contractions"""
    lo=lo.copy(); hi=hi.copy()
    for rnd in range(12):
        S=samples(lo,hi); D=np.stack([md2(S,lo,hi,f) for f in range(6)],1)   # (n,6)
        close=D<=L2e
        if np.any(~close.any(1)): return 'W'
        any_=False
        single=close.sum(1)==1
        for f in range(6):
            P=S[single & close[:,f]]
            if len(P)==0: continue
            dym=np.maximum(0,np.maximum(lo[2*f+1]-P[:,1],P[:,1]-hi[2*f+1])); dxm=np.maximum(0,np.maximum(lo[2*f]-P[:,0],P[:,0]-hi[2*f]))
            rx=np.sqrt(np.maximum(0,L2e-dym**2)); ry=np.sqrt(np.maximum(0,L2e-dxm**2))
            nlo=[max(lo[2*f],(P[:,0]-rx).max()), max(lo[2*f+1],(P[:,1]-ry).max())]
            nhi=[min(hi[2*f],(P[:,0]+rx).min()), min(hi[2*f+1],(P[:,1]+ry).min())]
            for a in range(2):
                w=hi[2*f+a]-lo[2*f+a]
                if nlo[a]-lo[2*f+a]>max(1e-7,0.02*w): lo[2*f+a]=nlo[a]; any_=True
                if hi[2*f+a]-nhi[a]>max(1e-7,0.02*w): hi[2*f+a]=nhi[a]; any_=True
            if lo[2*f]>hi[2*f] or lo[2*f+1]>hi[2*f+1]: return 'E'
        if not any_: break
    return (lo,hi)
def dfs2(args):
    lo,hi,cap=args; st={'W':0,'E':0,'L':0,'acc':0,'anc':0,'nodes':0,'abort':0,'Ltry':0}; stack=[(lo,hi)]
    while stack:
        lo,hi=stack.pop(); st['nodes']+=1
        if st['nodes']>cap: st['abort']=1; st['left']=len(stack); return st
        if not anchor_ok(lo,hi): st['anc']+=1; continue
        if in_acc(lo,hi): st['acc']+=1; continue
        r=wc(lo,hi)
        if r=='W': st['W']+=1; continue
        if r=='E': st['E']+=1; continue
        lo,hi=r
        if in_acc(lo,hi): st['acc']+=1; continue
        w=(hi-lo)/2; b=-1; info=None
        if w.max()<0.02:
            st['Ltry']+=1; b,info=leaf_bound((lo+hi)/2,w)
            if b>T: st['L']+=1; continue
        # one-step lookahead: pick the coordinate whose bisection closes the most children
        best=None
        for q in range(12):
            if hi[q]-lo[q]<1e-12: continue
            mid=(lo[q]+hi[q])/2; sc=0
            for (cl,ch) in ((lo,np.r_[hi[:q],mid,hi[q+1:]]),(np.r_[lo[:q],mid,lo[q+1:]],hi)):
                if not anchor_ok(cl,ch) or in_acc(cl,ch): sc+=1; continue
                r2=wc(cl,ch)
                if r2=='W' or r2=='E': sc+=1; continue
                cl2,ch2=r2; ww=(ch2-cl2)/2
                if ww.max()<0.02:
                    bb,_=leaf_bound((cl2+ch2)/2,ww)
                    if bb>T: sc+=1
            key=(sc,hi[q]-lo[q])
            if best is None or key>best[0]: best=(key,q)
        q=best[1]; mid=(lo[q]+hi[q])/2
        h1=hi.copy(); h1[q]=mid; l2=lo.copy(); l2[q]=mid
        stack.append((lo,h1)); stack.append((l2,hi))
    return st
if __name__=='__main__':
    depth=int(MY[0]) if MY else 8; cap=int(MY[1]) if len(MY)>1 else 200000; nproc=int(MY[2]) if len(MY)>2 else 10
    lo,hi=root(); fr=[(lo,hi)]
    for d in range(depth):
        nf=[]
        for l,h in fr:
            if not anchor_ok(l,h) or in_acc(l,h): continue
            a,c=split(l,h,None); nf+=[a,c]
        fr=nf
    print('frontier',len(fr)); sys.stdout.flush()
    tot={}; t0=time.time()
    with Pool(nproc) as P:
        for i,st in enumerate(P.imap_unordered(dfs2,[(l,h,cap) for l,h in fr])):
            for k,v in st.items(): tot[k]=tot.get(k,0)+v
            if i%8==0: print(i,tot,round(time.time()-t0)); sys.stdout.flush()
    print('TOTAL',tot,round(time.time()-t0))
