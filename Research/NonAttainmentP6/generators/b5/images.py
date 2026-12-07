import numpy as np, itertools
import sys; sys.path.insert(0,"."); from land import MS
RT2=0.298727065
ANC=np.array([(0,0),(1,0),(0,2/3),(1,2/3),(0.5,1/3),(0.5,1)])
def symm(b,P):
    sw,fx,fy=b; X=P[:,1] if sw else P[:,0]; Y=P[:,0] if sw else P[:,1]
    X=1-X if fx else X; Y=1-Y if fy else Y
    return np.c_[X,Y]
def images(Fc,tol=RT2):
    out=[]
    for b in itertools.product([0,1],repeat=3):
        P=symm(b,Fc)
        for perm in itertools.permutations(range(6)):
            G=P[list(perm)]
            if np.all(np.sqrt(((G-ANC)**2).sum(1))<=tol+1e-12):
                out.append((b,perm,G.ravel()))
    # dedupe configurations
    uniq=[]
    for b,perm,G in out:
        if not any(np.abs(G-u[2]).max()<1e-9 for u in uniq): uniq.append((b,perm,G))
    return out,uniq
if __name__=='__main__':
    out,u=images(MS)
    print('MS anchor-labeled images: total',len(out),'distinct',len(u))
    for b,perm,G in u: print(b,perm,np.round(G,4))
    comp=np.load('../loc2/competitor.npy').reshape(6,2)
    out,u=images(comp); print('competitor images',len(out),'distinct',len(u))
    for b,perm,G in u: print(b,perm,np.round(G,4))
