# Generate an exact rational LocalCert for the Melissen-Schuur configuration.
import sympy as sp, numpy as np, mpmath as mp
from fractions import Fraction as Fr
from scipy.optimize import nnls
mp.mp.dps=50
DEN=10**12
a=mp.mpf('0.141644943635410191531986244192447647822301192132736559878637')
u=mp.mpf('0.736989415317136632942717051028843732331237834651414584972078')
c=mp.mpf('0.818137758893326355271338753422097856287086365824947200617245')
v=mp.mpf('0.758985179138221360905594796646270180309341561483680237308872')
import sys, numpy as _np
if len(sys.argv)>1 and sys.argv[1].startswith('valley'):
    _da=mp.mpf(sys.argv[1].split(':')[1])
    def _eqs(a_,u_,c_,v_,R_):
        h=mp.mpf(1)/2
        return [a_**2+(1-u_)**2-R_**2,(a_-c_+h)**2+(1-v_)**2-R_**2,(1-c_)**2+(u_-h)**2-R_**2,(1-2*a_-c_)**2+(h+u_-2*v_)**2-R_**2]
    _a=a+_da; _u,_c,_v,_R=mp.findroot(lambda p,q,r_,t: _eqs(_a,p,q,r_,t),[u,c,v,mp.mpf('0.2987')])
    FMS=[(_a,_u),(_a+_c-mp.mpf(1)/2,_v),(_c,mp.mpf(3)/2-_u),(1-_a,1-_u),(mp.mpf(3)/2-_a-_c,1-_v),(1-_c,_u-mp.mpf(1)/2)]
    print('valley R',mp.nstr(_R,12))
elif len(sys.argv)>1 and sys.argv[1]=='comp':
    _F=_np.load('../num/competitor.npy').reshape(6,2)
    FMS=[(mp.mpf(repr(float(x))),mp.mpf(repr(float(y)))) for x,y in _F]
else:
    FMS=[(a,u),(a+c-mp.mpf(1)/2,v),(c,mp.mpf(3)/2-u),(1-a,1-u),(mp.mpf(3)/2-a-c,1-v),(1-c,u-mp.mpf(1)/2)]
FR=[(Fr(int(mp.nint(x*DEN)),DEN),Fr(int(mp.nint(y*DEN)),DEN)) for x,y in FMS]
X=sp.symbols('x0:12')
P=[(X[2*m],X[2*m+1]) for m in range(6)]
# contacts: (type, facilities, boundary data)
if len(sys.argv)>1 and sys.argv[1]=='comp':
    contacts=[('corner',[1],(0,0)),('corner',[4],(1,0)),('corner',[0],(0,1)),('corner',[2],(1,1)),
     ('edge_y',[0,2],1),('edge_x',[0,3],0),('edge_x',[1,3],0),('edge_y',[1,4],0),
     ('edge_x',[2,5],1),('edge_x',[4,5],1),('triple',[2,3,5],None),('triple',[3,4,5],None)]
else:
    contacts=[('corner',[0],(0,1)),('corner',[2],(1,1)),('corner',[3],(1,0)),('corner',[5],(0,0)),
     ('edge_y',[0,1],1),('edge_y',[1,2],1),('edge_y',[3,4],0),('edge_y',[4,5],0),
     ('edge_x',[0,5],0),('edge_x',[2,3],1),('triple',[1,4,5],None),('triple',[1,2,4],None)]
def vertex_expr(t,act,bd):
    if t=='corner': return (sp.Integer(bd[0]),sp.Integer(bd[1]))
    if t=='edge_y':
        (xi,yi),(xj,yj)=P[act[0]],P[act[1]]; yb=bd
        xs=((xj**2+(yb-yj)**2)-(xi**2+(yb-yi)**2))/(2*(xj-xi)); return (xs,sp.Integer(yb))
    if t=='edge_x':
        (xi,yi),(xj,yj)=P[act[0]],P[act[1]]; xb=bd
        ys=(((xb-xj)**2+yj**2)-((xb-xi)**2+yi**2))/(2*(yj-yi)); return (sp.Integer(xb),ys)
    (xa,ya),(xb_,yb_),(xc,yc)=[P[m] for m in act]
    M=sp.Matrix([[2*(xb_-xa),2*(yb_-ya)],[2*(xc-xa),2*(yc-ya)]]); r=sp.Matrix([xb_**2+yb_**2-xa**2-ya**2,xc**2+yc**2-xa**2-ya**2])
    s=M.LUsolve(r); return (s[0],s[1])
sub={X[2*m]:sp.Rational(FR[m][0].numerator,FR[m][0].denominator) for m in range(6)}
sub.update({X[2*m+1]:sp.Rational(FR[m][1].numerator,FR[m][1].denominator) for m in range(6)})
def rq(e,den=10**15):  # round exact sympy rational/float to Fraction with given denominator
    val=sp.Rational(e) if not isinstance(e,Fr) else e
    f=Fr(int(val.p),int(val.q)) if not isinstance(val,Fr) else val
    return Fr(round(f*den),den)
wits=[]
for t,act,bd in contacts:
    W={}
    for cc,e in enumerate(vertex_expr(t,act,bd)):
        v0=sp.Rational(e.subs(sub)) if e.free_symbols else e
        A=[sp.diff(e,X[i]).subs(sub) if e.free_symbols else 0 for i in range(12)]
        T=[[sp.diff(e,X[i],X[j]).subs(sub) if e.free_symbols else 0 for j in range(12)] for i in range(12)]
        W['v%d'%cc]=rq(sp.Rational(v0)) if e.free_symbols else Fr(int(e))
        W['A%d'%cc]=[rq(sp.Rational(x)) for x in A]
        Tm=[[rq(sp.Rational(T[i][j])) for j in range(12)] for i in range(12)]
        for i in range(12):
            for j in range(i+1,12): Tm[j][i]=Tm[i][j]
        W['T%d'%cc]=Tm
    wits.append(W)
print('witnesses built')
import pickle; pickle.dump((FR,wits,contacts),open(sys.argv[2] if len(sys.argv)>2 else 'wits.pkl','wb'))
