# Exact (integer) ports of the P6Loc checker primitives.  Any instruction emitted by the
# generator is first verified here; the Lean kernel re-verifies everything.
SC=1<<30
Ln,Ld=298727065,10**9
T=Ln*Ln*SC*SC; D=Ld*Ld; Tn=Ln*Ln; Td=Ld*Ld
ANC6=[(0,0),(6,0),(0,4),(6,4),(3,2),(3,6)]
def gapN(a,b0,b1): return max(max(a-b1,0),max(b0-a,0))
def minSqN(px,py,b): return gapN(px,b[0],b[1])**2+gapN(py,b[2],b[3])**2
def farN(px,py,b): return T < D*minSqN(px,py,b)
def inQN(px,py): return px<=SC and py<=SC
def allFar(B,px,py): return all(farN(px,py,B[f]) for f in range(6))
def othersFar(B,i,px,py): return all(f==i or farN(px,py,B[f]) for f in range(6))
def conValid(b,px,py,nb):
    dxm=gapN(px,b[0],b[1]); dym=gapN(py,b[2],b[3])
    sub=lambda a,c: max(a-c,0)
    c1=(nb[0]<=b[0]) or (nb[0]<=px and T<=D*(sub(px,nb[0])**2+dym**2))
    c2=(b[1]<=nb[1]) or (px<=nb[1] and T<=D*(sub(nb[1],px)**2+dym**2))
    c3=(nb[2]<=b[2]) or (nb[2]<=py and T<=D*(sub(py,nb[2])**2+dxm**2))
    c4=(b[3]<=nb[3]) or (py<=nb[3] and T<=D*(sub(nb[3],py)**2+dxm**2))
    return c1 and c2 and c3 and c4
def emptyN(b): return b[1]<b[0] or b[3]<b[2]
def ancFar(k,b):
    ax,ay=ANC6[k]
    return 36*T < D*(gapN(ax*SC,6*b[0],6*b[1])**2+gapN(ay*SC,6*b[2],6*b[3])**2)
def boxSub(A,B): return all(B[f][0]<=A[f][0] and A[f][1]<=B[f][1] and B[f][2]<=A[f][2] and A[f][3]<=B[f][3] for f in range(6))
# conversion between facility-box form B[f]=(x0,x1,y0,y1) and coordinate form C[i]=(lo,hi)
def toC(B): return [(B[i//2][0],B[i//2][1]) if i%2==0 else (B[i//2][2],B[i//2][3]) for i in range(12)]
def toB(C): return [(C[2*f][0],C[2*f][1],C[2*f+1][0],C[2*f+1][1]) for f in range(6)]
