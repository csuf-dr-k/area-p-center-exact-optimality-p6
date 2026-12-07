import pickle, math, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import nnls
import sys
FR,wits,contacts=pickle.load(open(sys.argv[1],'rb'))
RHO=Fr(1,500)
def unit(k): return [Fr(1) if i==k else Fr(0) for i in range(12)]
def avec(w,m,c): return w['v%d'%c]-FR[m][c]
def lvec(w,m,c): A=w['A%d'%c]; e=unit(2*m+c); return [A[i]-e[i] for i in range(12)]
def Cq(w,m): return avec(w,m,0)**2+avec(w,m,1)**2
def Gq(w,m): a0,a1=avec(w,m,0),avec(w,m,1); l0,l1=lvec(w,m,0),lvec(w,m,1); return [2*(a0*l0[i]+a1*l1[i]) for i in range(12)]
def Nq(w,m):
    a0,a1=avec(w,m,0),avec(w,m,1); l0,l1=lvec(w,m,0),lvec(w,m,1); T0,T1=w['T0'],w['T1']
    return [[l0[i]*l0[j]+l1[i]*l1[j]+a0*T0[i][j]+a1*T1[i][j] for j in range(12)] for i in range(12)]
def nsq(u): return sum(x*x for x in u)
def up_sqrt(q,grid=10**12):  # rational upper bound of sqrt(q)
    s=Fr(math.ceil(math.sqrt(float(q))*grid)+1,grid)
    while s*s<q: s+=Fr(1,grid)
    return s
own=[act[0] for _,act,_ in contacts]
G=np.array([[float(x) for x in Gq(wits[k],own[k])] for k in range(12)])
A=np.vstack([G.T,1000*np.ones((1,12))]); b=np.r_[np.zeros(12),1000]
mu_f,_=nnls(A,b)
mu=[Fr(round(x*10**12),10**12) for x in mu_f]; mu[-1]+=1-sum(mu)
assert all(x>=0 for x in mu) and sum(mu)==1
print('mu',[float(x) for x in mu])
s=[[max(sum(abs(x) for x in row) for row in wits[k]['T%d'%c]) for c in range(2)] for k in range(12)]
alpha=[[[up_sqrt(nsq(lvec(wits[k],m,c))) for c in range(2)] for m in range(6)] for k in range(12)]
kap=[max(alpha[k][m][0]*s[k][0]+alpha[k][m][1]*s[k][1] for m in range(6)) for k in range(12)]
beta=[[up_sqrt(nsq([Gq(wits[k],own[k])[i]-Gq(wits[k],m)[i] for i in range(12)])) for m in range(6)] for k in range(12)]
Nown=[Nq(wits[k],own[k]) for k in range(12)]
nu=[[sum(abs(Nown[k][i][j]-Nq(wits[k],m)[i][j]) for i in range(12) for j in range(12)) for m in range(6)] for k in range(12)]
Del=[max(Fr(0),max(Cq(wits[k],own[k])-Cq(wits[k],m)+beta[k][m]*RHO+nu[k][m]*RHO**2 for m in range(6))) for k in range(12)]
aw=[[up_sqrt(nsq(wits[k]['A%d'%c])) if any(wits[k]['A%d'%c]) else Fr(0) for c in range(2)] for k in range(12)]
for k in range(12):
    for c in range(2):
        v=wits[k]['v%d'%c]; m_=aw[k][c]*RHO+s[k][c]*RHO**2/2
        assert v-m_>=0 and v+m_<=1, ('witness out',k,c,float(v),float(m_))
Ntot=[[sum(mu[k]*Nown[k][i][j] for k in range(12)) for j in range(12)] for i in range(12)]
Gtot=[sum(mu[k]*Gq(wits[k],own[k])[i] for k in range(12)) for i in range(12)]
Ctot=sum(mu[k]*Cq(wits[k],own[k]) for k in range(12)); Dtot=sum(mu[k]*Del[k] for k in range(12)); Ktot=sum(mu[k]*kap[k] for k in range(12))
betaG=up_sqrt(nsq(Gtot))
Nf=np.array([[float(x) for x in r] for r in Ntot]); lmin=np.linalg.eigvalsh(Nf).min()
LAM=Fr(math.floor(lmin*0.95*10**6),10**6)
Mf=Nf-float(LAM)*np.eye(12)
# LDL^T (no pivoting) in floats
n=12; Lf=np.eye(n); Df=np.zeros(n)
for j in range(n):
    Df[j]=Mf[j,j]-sum(Lf[j,k]**2*Df[k] for k in range(j))
    for i in range(j+1,n):
        Lf[i,j]=(Mf[i,j]-sum(Lf[i,k]*Lf[j,k]*Df[k] for k in range(j)))/Df[j]
L=[[Fr(round(Lf[i][j]*10**12),10**12) for j in range(n)] for i in range(n)]
D=[Fr(math.floor(Df[k]*10**12),10**12) for k in range(n)]
assert all(x>=0 for x in D)
Res=[[Ntot[i][j]-(LAM if i==j else 0)-sum(L[i][k]*D[k]*L[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
eps_=sum(abs(Res[i][j]) for i in range(n) for j in range(n)); EPS=Fr(math.ceil(float(eps_)*10**12)+1,10**12)
assert eps_<=EPS
lamfin=LAM-EPS-Ktot*RHO; Cfin=Ctot-Dtot-betaG*RHO
print('lmin',lmin,'LAM',float(LAM),'EPS',float(EPS),'Ktot',float(Ktot),'lam_final',float(lamfin))
print('Ctot',float(Ctot),'Dtot',float(Dtot),'betaG',float(betaG),'C_final',float(Cfin),'sqrt',math.sqrt(float(Cfin)))
pickle.dump(dict(mu=mu,own=own,s=s,alpha=alpha,kap=kap,beta=beta,nu=nu,Del=Del,aw=aw,L=L,D=D,LAM=LAM,EPS=EPS,betaG=betaG,RHO=RHO,lamfin=lamfin,Cfin=Cfin),open(sys.argv[2],'wb'))
