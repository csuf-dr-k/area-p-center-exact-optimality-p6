import numpy as np, glob
from scipy.optimize import linear_sum_assignment
a=0.14164494363541019;u=0.73698941531713663;c=0.81813775889332636;v=0.75898517913822136
FMS=np.array([(a,u),(a+c-.5,v),(c,1.5-u),(1-a,1-u),(1.5-a-c,1-v),(1-c,u-.5)])
COMP=np.load('competitor.npy').reshape(6,2)
def imgs(G0):
    out=[]
    for s in range(8):
        G=G0.copy()
        if s&1: G=G[:,::-1].copy()
        if s&2: G[:,0]=1-G[:,0]
        if s&4: G[:,1]=1-G[:,1]
        out.append(G)
    return out
IM_MS=imgs(FMS); IM_C=imgs(COMP)
def dist(F,ims):
    best=9
    for G in ims:
        C=np.abs(F[:,None,:]-G[None]).max(2); r,cc=linear_sum_assignment(C); best=min(best,C[r,cc].max())
    return best
rows=np.vstack([np.load(f) for f in glob.glob('lloyd_*.npy')])
rows=rows[np.argsort(rows[:,0])]
print('total runs',len(rows),'below 0.2998:',(rows[:,0]<0.2998).sum())
others=[]
for row in rows[rows[:,0]<0.2998]:
    F=row[1:].reshape(6,2); dm=dist(F,IM_MS); dc=dist(F,IM_C)
    if dm>0.03 and dc>0.02: others.append((row[0],F))
print('not near M-S valley (0.03) nor competitor (0.02):',len(others))
# cluster the others
reps=[]
for val,F in others:
    if not any(dist(F,imgs(G))<0.02 for _,G in reps): reps.append((val,F))
for val,F in reps:
    print(round(val,6), np.round(F[np.lexsort((F[:,0],F[:,1]))].ravel(),3))
np.save('other_reps.npy',np.array([np.r_[v_,F.ravel()] for v_,F in reps]) if reps else np.zeros((0,13)))
