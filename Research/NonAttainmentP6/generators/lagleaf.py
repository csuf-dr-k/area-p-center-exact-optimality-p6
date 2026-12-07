# Exact Python port of the Lean leaf checker P6G.leafOK (integer arithmetic) + LP weight selection.
import numpy as np, itertools
from scipy.optimize import linprog
SC=1073741824; UU=2*SC; SA=1048576
def ediv(a,b):
    if b==0: return 0
    q=a//abs(b); return q if b>0 else -q
def idx(m,c): return 2*m+c
# box: list of 12 (lo,hi) Nat
def cen(B,i): return B[i][0]+B[i][1]
def wd(B,i): return B[i][1]-B[i][0]
def coef(entries):
    v=[0]*12
    for i,x in entries: v[i]+=x
    return v
def tdiv(a,b):
    if b==0: return 0
    q=abs(a)//abs(b)
    return q if (a>=0)==(b>0) or a==0 else -q
def wit(B,ct):
    """exact port of P6G.witF (values)"""
    kind,fa,fb,fc,side,own,mu=ct; S=SA; Uz=UU
    cz=lambda m,c: cen(B,idx(m,c))
    if kind==0:
        return [S*Uz*(side%2), S*Uz*(side//2)], [[0]*12,[0]*12]
    if kind==1:
        xa,ya,xb,yb=cz(fa,0),cz(fa,1),cz(fb,0),cz(fb,1); Y=Uz*side
        num=(xb*xb+(Y-yb)**2)-(xa*xa+(Y-ya)**2); dx=xb-xa; den=2*dx; q=den*dx
        A0=coef([(2*fa,tdiv((num-xa*den)*S,q)),(2*fa+1,tdiv((Y-ya)*den*S,q)),
                 (2*fb,tdiv((xb*den-num)*S,q)),(2*fb+1,tdiv((yb-Y)*den*S,q))])
        return [tdiv(num*S,den), Y*S], [A0,[0]*12]
    if kind==2:
        xa,ya,xb,yb=cz(fa,0),cz(fa,1),cz(fb,0),cz(fb,1); X=Uz*side
        num=(yb*yb+(X-xb)**2)-(ya*ya+(X-xa)**2); dy=yb-ya; den=2*dy; q=den*dy
        A1=coef([(2*fa,tdiv((X-xa)*den*S,q)),(2*fa+1,tdiv((num-ya*den)*S,q)),
                 (2*fb,tdiv((xb-X)*den*S,q)),(2*fb+1,tdiv((yb*den-num)*S,q))])
        return [X*S, tdiv(num*S,den)], [[0]*12,A1]
    xa,ya,xb,yb,xc,yc=cz(fa,0),cz(fa,1),cz(fb,0),cz(fb,1),cz(fc,0),cz(fc,1)
    m11,m12,m21,m22=xb-xa,yb-ya,xc-xa,yc-ya
    D=m11*m22-m12*m21; R1=(xb*xb+yb*yb)-(xa*xa+ya*ya); R2=(xc*xc+yc*yc)-(xa*xa+ya*ya)
    Px=R1*m22-R2*m12; Py=m11*R2-m21*R1; D2=2*D; E=D2*D
    ax,ay,bx,bY,cx,cy=xa*D2-Px,ya*D2-Py,xb*D2-Px,yb*D2-Py,xc*D2-Px,yc*D2-Py
    ua=m22-m12; va=m11-m21
    A0=coef([(2*fa,tdiv(-(ua*ax*S),E)),(2*fa+1,tdiv(-(ua*ay*S),E)),(2*fb,tdiv(m22*bx*S,E)),(2*fb+1,tdiv(m22*bY*S,E)),
             (2*fc,tdiv(-(m12*cx*S),E)),(2*fc+1,tdiv(-(m12*cy*S),E))])
    A1=coef([(2*fa,tdiv(-(va*ax*S),E)),(2*fa+1,tdiv(-(va*ay*S),E)),(2*fb,tdiv(-(m21*bx*S),E)),(2*fb+1,tdiv(-(m21*bY*S),E)),
             (2*fc,tdiv(m11*cx*S,E)),(2*fc+1,tdiv(m11*cy*S,E))])
    return [tdiv(Px*S,D2), tdiv(Py*S,D2)], [A0,A1]
def absW(f,B): return sum(abs(f[i])*wd(B,i) for i in range(12))
def contact_data(B,ct):
    V,A=wit(B,ct); own=ct[5]
    alpha=lambda m,c: V[c]-SA*cen(B,idx(m,c))
    Lam=lambda m,c: [A[c][i]-(SA if i==idx(m,c) else 0) for i in range(12)]
    CZ=lambda m: alpha(m,0)**2+alpha(m,1)**2
    def gZ(m):
        L0,L1=Lam(m,0),Lam(m,1); a0,a1=alpha(m,0),alpha(m,1)
        return [2*(a0*L0[i]+a1*L1[i]) for i in range(12)]
    gapZ=lambda m,c: max(0,abs(alpha(m,c))-(absW(A[c],B)+SA*wd(B,idx(m,c))))
    inq=(0<=V[0]-absW(A[0],B) and V[0]+absW(A[0],B)<=SA*UU and 0<=V[1]-absW(A[1],B) and V[1]+absW(A[1],B)<=SA*UU)
    go=gZ(own); Co=CZ(own); hiq=Co+absW(go,B)
    Dl=[]
    for m in range(6):
        if m==own: Dl.append(0); continue
        if hiq<=gapZ(m,0)**2+gapZ(m,1)**2: Dl.append(0); continue
        gm=gZ(m); Dl.append(Co-CZ(m)+absW([go[i]-gm[i] for i in range(12)],B))
    Dlt=max(Dl)
    return inq, Co, Dlt, go
def leafOK(Tn,Td,B,cs):
    tot=0; G=[0]*12; M=0
    for ct in cs:
        inq,Co,Dl,go=contact_data(B,ct)
        if not inq: return False,None
        mu=ct[6]; tot+=mu*(Co-Dl); M+=mu
        for i in range(12): G[i]+=mu*go[i]
    val=tot-absW(G,B)
    return M*(SA*UU)**2*Tn < val*Td, (val,M)
TN=298727065**2; TD=10**18
PR=list(itertools.combinations(range(6),2)); TR=list(itertools.combinations(range(6),3))
def candidates(F):
    """candidate contacts at configuration F (floats): Voronoi vertices with near-max min-distance"""
    cs=[]
    def nearest(p):
        d=np.sqrt(((F-p)**2).sum(1)); return d,d.min()
    for side,(x,y) in enumerate([(0,0),(1,0),(0,1),(1,1)]):
        d,dm=nearest(np.array([x,y])); cs.append(((0,0,0,0,side,int(np.argmin(d)),0),dm))
    for i,j in PR:
        (x1,y1),(x2,y2)=F[i],F[j]
        for yb in (0,1):
            if abs(x2-x1)>1e-12:
                xs=((x2**2+(yb-y2)**2)-(x1**2+(yb-y1)**2))/(2*(x2-x1))
                if 0<xs<1:
                    d,dm=nearest(np.array([xs,yb]))
                    if d[i]<=dm+1e-9: cs.append(((1,i,j,0,yb,i,0),dm))
        for xb in (0,1):
            if abs(y2-y1)>1e-12:
                ys=(((xb-x2)**2+y2**2)-((xb-x1)**2+y1**2))/(2*(y2-y1))
                if 0<ys<1:
                    d,dm=nearest(np.array([xb,ys]))
                    if d[i]<=dm+1e-9: cs.append(((2,i,j,0,xb,i,0),dm))
    for i,j,k in TR:
        A=np.array([F[j]-F[i],F[k]-F[i]])*2; b=np.array([F[j]@F[j]-F[i]@F[i],F[k]@F[k]-F[i]@F[i]])
        if abs(np.linalg.det(A))>1e-12:
            p=np.linalg.solve(A,b)
            if 0<p[0]<1 and 0<p[1]<1:
                d,dm=nearest(p)
                if d[i]<=dm+1e-9: cs.append(((3,i,j,k,0,i,0),dm))
    return cs
def box_from(F0,w):
    return [(int(np.floor((F0[i]-w[i])*SC)),int(np.ceil((F0[i]+w[i])*SC))) for i in range(12)]
def try_leaf(B,dmin=0.27,MUS=2**32,info=False):
    lo=np.array([b[0] for b in B])/SC; hi=np.array([b[1] for b in B])/SC; F=((lo+hi)/2).reshape(6,2)
    cands=[ct for ct,dm in candidates(F) if dm>=dmin]
    rows=[]
    for ct in cands:
        inq,Co,Dl,go=contact_data(B,ct)
        if inq: rows.append((ct,Co,Dl,go))
    if not rows: return (None,None) if info else None
    w=np.array([wd(B,i) for i in range(12)],float)/UU          # real half-widths
    K=len(rows); sc=float(SA*UU)**2; T=TN/TD
    scale=max(1e-12,float(w.max())**2)                          # objective scale
    Cv=np.array([(r[1]-r[2])/sc-T for r in rows])/scale
    G=np.array([[x*UU/sc for x in r[3]] for r in rows])        # gradient per real unit
    c=np.r_[-Cv,w/scale]; Aub=np.r_[np.c_[G.T,-np.eye(12)],np.c_[-G.T,-np.eye(12)]]
    res=linprog(c,A_ub=Aub,b_ub=np.zeros(24),A_eq=np.r_[np.ones(K),np.zeros(12)][None],b_eq=[1],
                bounds=[(0,None)]*(K+12),method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    if res.status!=0: return (None,None) if info else None
    mu=np.round(res.x[:K]*MUS).astype(int)
    cs=[tuple(list(r[0][:6])+[int(m)]) for r,m in zip(rows,mu) if m>0]
    ok,_=leafOK(TN,TD,B,cs)
    if info:
        mu_f=res.x[:K]; Gt=mu_f@G; bnd=-res.fun*scale
        return (cs if ok else None),(bnd,Gt,w)
    return cs if ok else None
