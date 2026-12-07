import numpy as np, itertools
from scipy.optimize import minimize
a=0.141644943635410191531986244192447647822301192132736559878637
u=0.736989415317136632942717051028843732331237834651414584972078
c=0.818137758893326355271338753422097856287086365824947200617245
v=0.758985179138221360905594796646270180309341561483680237308872
R=0.298727062236919158767304868374556989962597484935700247705826
MS=np.array([(a,u),(a+c-.5,v),(c,1.5-u),(1-a,1-u),(1.5-a-c,1-v),(1-c,u-.5)])
TR=list(itertools.combinations(range(6),3)); PR=list(itertools.combinations(range(6),2))
def phi(F):
    F=F.reshape(6,2); cand=[(0,0),(1,0),(0,1),(1,1)]
    for i,j in PR:
        (x1,y1),(x2,y2)=F[i],F[j]
        for yb in (0,1):
            if abs(x2-x1)>1e-14:
                xs=((x2**2+(yb-y2)**2)-(x1**2+(yb-y1)**2))/(2*(x2-x1))
                if 0<=xs<=1: cand.append((xs,yb))
        for xb in (0,1):
            if abs(y2-y1)>1e-14:
                ys=(((xb-x2)**2+y2**2)-((xb-x1)**2+y1**2))/(2*(y2-y1))
                if 0<=ys<=1: cand.append((xb,ys))
    for i,j,k in TR:
        A=np.array([F[j]-F[i],F[k]-F[i]])*2; b=np.array([F[j]@F[j]-F[i]@F[i],F[k]@F[k]-F[i]@F[i]])
        if abs(np.linalg.det(A))>1e-14:
            p=np.linalg.solve(A,b)
            if 0<=p[0]<=1 and 0<=p[1]<=1: cand.append(tuple(p))
    C=np.array(cand); D=np.sqrt(((C[:,None,:]-F[None])**2).sum(2)).min(1)
    return D.max()
if __name__=='__main__':
    x0=MS.ravel()
    print('phi(MS)-R',phi(x0)-R)
    # valley direction: numerical gradient matrix of contact functions -> use symmetric family
    import mpmath as mp
    def eqs(a_,u_,c_,v_,R_):
        h=0.5
        return [a_**2+(1-u_)**2-R_**2,(a_-c_+h)**2+(1-v_)**2-R_**2,(1-c_)**2+(u_-h)**2-R_**2,(1-2*a_-c_)**2+(h+u_-2*v_)**2-R_**2]
    from scipy.optimize import fsolve
    def fam(da):
        aa=a+da; sol=fsolve(lambda p: eqs(aa,*p),[u,c,v,R],xtol=1e-15)
        uu,cc,vv,RR=sol
        return np.array([(aa,uu),(aa+cc-.5,vv),(cc,1.5-uu),(1-aa,1-uu),(1.5-aa-cc,1-vv),(1-cc,uu-.5)]).ravel(),RR
    for da in [0.001,0.002,0.005,0.01,0.02,0.03]:
        Fp,Rp=fam(da); Fm,Rm=fam(-da)
        print('da %.3f  |dF|=%.5f  R+=%.3e (phi %.3e)  R-=%.3e (phi %.3e)'%(da,np.linalg.norm(Fp-x0),Rp-R,phi(Fp)-R,Rm-R,phi(Fm)-R))
    d0=(fam(1e-5)[0]-fam(-1e-5)[0]); d0/=np.linalg.norm(d0)
    np.save('d0.npy',d0)
    rng=np.random.default_rng(1)
    for t in [0.002,0.005,0.01,0.02]:
        best=[]
        for trial in range(30):
            d=rng.normal(size=12); d-=d@d0*d0; d/=np.linalg.norm(d)
            f=lambda d_: phi(x0+t*(d_-(d_@d0)*d0)/np.linalg.norm(d_-(d_@d0)*d0))
            r=minimize(f,d,method='Nelder-Mead',options=dict(maxiter=4000,xatol=1e-9,fatol=1e-14))
            best.append(r.fun-R)
        rs=[phi(x0+t*(lambda d:(d/np.linalg.norm(d)))(rng.normal(size=12)-0))-R for _ in range(2000)]
        print('t=%.3f transverse-min excess %.3e  (median of mins %.3e)  random dirs: min %.3e median %.3e'%(t,min(best),np.median(best),min(rs),np.median(rs)))
