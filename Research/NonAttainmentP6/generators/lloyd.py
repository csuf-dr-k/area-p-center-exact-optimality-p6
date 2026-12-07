import numpy as np, sys, itertools
rng=np.random.default_rng(int(sys.argv[1])); NS=int(sys.argv[2])
SQ=np.array([(0,0),(1,0),(1,1),(0,1)],float)
def clip(poly,a,b):
    out=[]; n=len(poly)
    for k in range(n):
        P=poly[k]; Q=poly[(k+1)%n]; fp=a@P-b; fq=a@Q-b
        if fp<=0: out.append(P)
        if fp*fq<0: out.append(P+(Q-P)*(fp/(fp-fq)))
    return np.array(out) if out else np.zeros((0,2))
def cells(F):
    C=[]
    for i in range(6):
        poly=SQ.copy()
        for j in range(6):
            if j==i: continue
            poly=clip(poly,2*(F[j]-F[i]),F[j]@F[j]-F[i]@F[i])
            if len(poly)==0: break
        C.append(poly)
    return C
def mec(P):
    best=(P.mean(0),1e9)
    for i,j in itertools.combinations(range(len(P)),2):
        c=(P[i]+P[j])/2; r=np.max(np.linalg.norm(P-c,axis=1))
        if r<best[1]: best=(c,r)
    for i,j,k in itertools.combinations(range(len(P)),3):
        A=P[i];B=P[j];Cc=P[k]; M=2*np.array([B-A,Cc-A])
        if abs(np.linalg.det(M))<1e-14: continue
        c=np.linalg.solve(M,[B@B-A@A,Cc@Cc-A@A]); r=np.max(np.linalg.norm(P-c,axis=1))
        if r<best[1]: best=(c,r)
    return best
def cover(F):
    C=cells(F); return max(np.max(np.linalg.norm(c-F[i],axis=1)) if len(c) else 0 for i,c in enumerate(C))
out=[]
for s in range(NS):
    F=rng.random((6,2))
    for it in range(400):
        C=cells(F); G=F.copy()
        for i,c in enumerate(C):
            if len(c)>0: G[i]=mec(c)[0]
        G=np.clip(G,0,1)
        if np.abs(G-F).max()<1e-12: break
        F=0.5*F+0.5*G
    out.append((cover(F),F.ravel()))
out.sort(key=lambda t:t[0])
np.save('lloyd_%s.npy'%sys.argv[1],np.array([np.r_[f,x] for f,x in out]))
print(np.round(np.array([f for f,_ in out])[:25],7))
