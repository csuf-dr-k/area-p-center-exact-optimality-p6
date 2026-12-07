# Global float prototype of the localization B&B in the anchor-labeled frame (feasibility only; NOT rigorous)
import sys, time, numpy as np
sys.path.insert(0,'.')
sys.argv=[sys.argv[0],'0.001','0.002','wide','box']+sys.argv[1:]
exec(open('lagbb2.py').read().split("RA=float(sys.argv[2])")[0])
from images import images, ANC
from land import MS
from multiprocessing import Pool
RA=0.002; HA=RA/np.sqrt(12)
_,U=images(MS); ACCS=[G for _,_,G in U]
def root():
    lo=np.zeros(12); hi=np.zeros(12)
    for i,(ax,ay) in enumerate(ANC):
        lo[2*i]=max(0,ax-RT2); hi[2*i]=min(1,ax+RT2); lo[2*i+1]=max(0,ay-RT2); hi[2*i+1]=min(1,ay+RT2)
    return lo,hi
def anchor_ok(lo,hi):
    # every facility box must meet the disk of radius RT2 around its anchor
    for i,(ax,ay) in enumerate(ANC):
        dx=max(0,lo[2*i]-ax,ax-hi[2*i]); dy=max(0,lo[2*i+1]-ay,ay-hi[2*i+1])
        if dx*dx+dy*dy>T: return False
    return True
def in_acc(lo,hi):
    for c in ACCS:
        if np.all(lo>=c-HA-1e-15) and np.all(hi<=c+HA+1e-15): return True
    return False
def split(lo,hi,info,b=None):
    w=(hi-lo)/2; score=w.copy()
    if info is not None and b is not None:
        mu,Gt,Nt=info
        if b> T-np.abs(Gt)@w*0.5: score=w*(np.abs(Gt)+0.05*np.abs(Gt).sum())
    q=int(np.argmax(score)); mid=(lo[q]+hi[q])/2
    for c in ACCS:
        alo=c-HA; ahi=c+HA
        if np.all(hi>alo) and np.all(lo<ahi):
            cand=[(hi[i]-lo[i],i,v) for i in range(12) for v in (alo[i],ahi[i]) if lo[i]<v<hi[i]]
            if cand: _,q,mid=max(cand); break
    h1=hi.copy(); h1[q]=mid; l2=lo.copy(); l2[q]=mid
    return (lo,h1),(l2,hi)
def dfs(args):
    lo,hi,cap=args; st={'leaf':0,'acc':0,'anc':0,'nodes':0,'abort':0}; stack=[(lo,hi)]
    while stack:
        lo,hi=stack.pop(); st['nodes']+=1
        if st['nodes']>cap: st['abort']=1; st['left']=len(stack); return st
        if not anchor_ok(lo,hi): st['anc']+=1; continue
        if in_acc(lo,hi): st['acc']+=1; continue
        F0=(lo+hi)/2; w=(hi-lo)/2
        b,info=leaf_bound(F0,w)
        if b>T: st['leaf']+=1; continue
        a,c=split(lo,hi,info,b); stack.append(a); stack.append(c)
    return st
if __name__=='__main__':
    depth=int(sys.argv[5]) if len(sys.argv)>5 else 10; cap=int(sys.argv[6]) if len(sys.argv)>6 else 200000
    lo,hi=root(); fr=[(lo,hi)]
    for d in range(depth):
        nf=[]
        for lo,hi in fr:
            if not anchor_ok(lo,hi) or in_acc(lo,hi): continue
            a,c=split(lo,hi,None); nf+= [a,c]
        fr=nf
    print('frontier',len(fr)); sys.stdout.flush()
    tot={}; t0=time.time()
    with Pool(int(sys.argv[7]) if len(sys.argv)>7 else 30) as P:
        for i,st in enumerate(P.imap_unordered(dfs,[(lo,hi,cap) for lo,hi in fr])):
            for k,v in st.items(): tot[k]=tot.get(k,0)+v
            if i%4==0: print(i,tot,round(time.time()-t0)); sys.stdout.flush()
    print('TOTAL',tot,round(time.time()-t0))
