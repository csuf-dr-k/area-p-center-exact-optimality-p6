# Float prototype: B&B with Lagrangian linear-moving-witness box leaves (NOT rigorous; feasibility only)
import numpy as np, itertools, sys, time
from scipy.optimize import linprog
sys.path.insert(0,'.')
from land import MS, R, phi
TR=list(itertools.combinations(range(6),3)); PR=list(itertools.combinations(range(6),2))
RT2=0.298727065; T=RT2**2
def contacts(F):
    """candidate vertices: (point p, facilities S, kind, fixed-coord mask) with numeric Jacobian rows"""
    out=[]
    for cx,cy in [(0,0),(1,0),(0,1),(1,1)]:
        out.append(('c',(cx,cy),None))
    for i,j in PR:
        for yb in (0,1): out.append(('ey',(i,j),yb))
        for xb in (0,1): out.append(('ex',(i,j),xb))
    for t in TR: out.append(('t',t,None))
    return out
def vert(kind,S,bd,F):
    if kind=='c': return np.array(S,float)
    if kind=='ey':
        i,j=S; (x1,y1),(x2,y2)=F[i],F[j]; yb=bd
        if abs(x2-x1)<1e-12: return None
        return np.array([((x2**2+(yb-y2)**2)-(x1**2+(yb-y1)**2))/(2*(x2-x1)),yb])
    if kind=='ex':
        i,j=S; (x1,y1),(x2,y2)=F[i],F[j]; xb=bd
        if abs(y2-y1)<1e-12: return None
        return np.array([xb,(((xb-x2)**2+y2**2)-((xb-x1)**2+y1**2))/(2*(y2-y1))])
    i,j,k=S; A=np.array([F[j]-F[i],F[k]-F[i]])*2; b=np.array([F[j]@F[j]-F[i]@F[i],F[k]@F[k]-F[i]@F[i]])
    if abs(np.linalg.det(A))<1e-12: return None
    return np.linalg.solve(A,b)
CT=contacts(None)
def leaf_bound(F0,w,want_detail=False):
    F=F0.reshape(6,2)
    rows=[]
    for kind,S,bd in CT:
        p=vert(kind,S,bd,F)
        if p is None or p.min()<-1e-9 or p.max()>1+1e-9: continue
        d=np.sqrt(((F-p)**2).sum(1)); dmin=d.min()
        if dmin < 0.27: continue          # far from critical: useless
        facs=[m for m in range(6) if d[m]<dmin+1e-9] if kind!='c' else [int(np.argmin(d))]
        if kind!='c' and len(facs)!=len(S): continue   # not a true Voronoi vertex
        # numeric Jacobian of p wrt 12 coords
        A=np.zeros((2,12)); h=1e-7
        if kind!='c':
            for q in range(12):
                Fp=F0.copy(); Fp[q]+=h; Fm=F0.copy(); Fm[q]-=h
                A[:,q]=(vert(kind,S,bd,Fp.reshape(6,2))-vert(kind,S,bd,Fm.reshape(6,2)))/(2*h)
        if kind=='ey': A[1,:]=0
        if kind=='ex': A[0,:]=0
        # witness stays in Q over box?
        ext=np.abs(A)@w
        if (p-ext).min()<0 or (p+ext).max()>1: continue
        own=facs[0]
        def lin(m):
            a=p-F[m]; L=A.copy(); L[0,2*m]-=1; L[1,2*m+1]-=1
            return a@a, 2*a@L, L
        C0,G0,L0=lin(own)
        hiq0=C0+np.abs(G0)@w            # upper bound of the owner's linearization over the box
        Del=0.0; ok=True
        pext=np.abs(A)@w
        for m in range(6):
            if m==own: continue
            Cm,Gm,Lm=lin(m)
            short=(C0-Cm)+np.abs(G0-Gm)@w          # linear-vs-linear shortfall
            # far test: distance between witness interval and facility box
            gap=np.maximum(0,np.abs(p-F[m])-pext-w[2*m:2*m+2]); far=gap@gap
            if far>=hiq0: continue
            Del=max(Del,short)
        N0=np.zeros((12,12)); Qk=0.0
        rows.append((C0-Del,G0,N0,Qk))
    if not rows: return -1,None
    K=len(rows); scl=max(1e-12,float(w.max())**2); Cv=(np.array([r[0]-r[3] for r in rows])-T)/scl; G=np.array([r[1] for r in rows])
    # LP: max sum mu_k Cv_k - sum_i t_i w_i ; t_i >= |sum mu_k G_ki| ; sum mu = 1   (centered and scaled)
    c=np.r_[-Cv, w/scl]; Aub=np.r_[np.c_[G.T,-np.eye(12)],np.c_[-G.T,-np.eye(12)]]; bub=np.zeros(24)
    Aeq=np.r_[np.ones(K),np.zeros(12)][None]; res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*(K+12),method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    if res.status!=0: return -1,None
    mu=res.x[:K]
    # exact (float) bound with this mu
    Ct=sum(mu[k]*rows[k][0] for k in range(K)); Gt=sum(mu[k]*rows[k][1] for k in range(K)); Nt=sum(mu[k]*rows[k][2] for k in range(K))
    bound=Ct-np.abs(Gt)@w
    return bound, (mu,Gt,Nt)
RA=float(sys.argv[2]) if len(sys.argv)>2 else 0.002
SPLIT=sys.argv[3] if len(sys.argv)>3 else 'wide'
ACC=sys.argv[4] if len(sys.argv)>4 else 'ball'
def inball(lo,hi,c,r):
    if ACC=='box': return np.all(lo>=c-r/np.sqrt(12)) and np.all(hi<=c+r/np.sqrt(12))
    return (np.maximum((lo-c)**2,(hi-c)**2)).sum()<=r*r
def bb(lo,hi,maxnodes=200000):
    st={'leaf':0,'acc':0,'nodes':0,'fail':0}; stack=[(lo,hi,0)]; maxd=0; t0=time.time()
    while stack:
        lo,hi,d=stack.pop(); st['nodes']+=1; maxd=max(maxd,d)
        if st['nodes']>maxnodes: print('ABORT',st); return st
        if inball(lo,hi,MS.ravel(),RA): st['acc']+=1; continue
        F0=(lo+hi)/2; w=(hi-lo)/2
        b,info=leaf_bound(F0,w)
        if b>T: st['leaf']+=1; continue
        # split
        score=w.copy()
        if SPLIT=='sens' and info is not None:
            mu,Gt,Nt=info; score=w*(1+np.abs(Nt).sum(1))
        q=int(np.argmax(score)); mid=F0[q]
        if ACC=='box':
            ha=RA/np.sqrt(12); cc=MS.ravel(); alo=cc-ha; ahi=cc+ha
            if np.all(hi>alo) and np.all(lo<ahi):   # overlaps accept box: cut along its faces first
                cand=[(hi[i]-lo[i],i,v) for i in range(12) for v in (alo[i],ahi[i]) if lo[i]<v<hi[i]]
                if cand:
                    _,q,mid=max(cand)
        h1=hi.copy(); h1[q]=mid; l2=lo.copy(); l2[q]=mid
        stack.append((lo,h1,d+1)); stack.append((l2,hi,d+1))
        if st['nodes']%2000==0: print(st,'depth',maxd,'t',round(time.time()-t0)); sys.stdout.flush()
    st['maxd']=maxd; return st
if __name__=='__main__':
    h=float(sys.argv[1]) if len(sys.argv)>1 else 0.005
    c=MS.ravel(); ha=RA/np.sqrt(12)
    if ACC=='box': h=ha*2**int(round(np.log2(h/ha)))
    print('root half-width',h,'accept radius',RA,ACC)
    print(bb(c-h,c+h))
