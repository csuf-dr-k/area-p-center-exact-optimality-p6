# Exact re-check of a generated certificate (mirrors P6X.run) and Lean emission.
import sys
from fractions import Fraction as Fr
SC=1073741824
Ln,Ld=int(sys.argv[1]),int(sys.argv[2]); certf=sys.argv[3]; name=sys.argv[4]; outf=sys.argv[5]
anch=[(Fr(0),Fr(0)),(Fr(1),Fr(0)),(Fr(0),Fr(2,3)),(Fr(1),Fr(2,3)),(Fr(1,2),Fr(1,3)),(Fr(1,2),Fr(1))]
L=Fr(Ln,Ld)
import math
def fl(q): return math.floor(q)
def ce(q): return math.ceil(q)
root=[]
for ax,ay in anch:
    root.append((fl(SC*max(Fr(0),ax-L)),ce(SC*min(Fr(1),ax+L)),fl(SC*max(Fr(0),ay-L)),ce(SC*min(Fr(1),ay+L))))
def gap(a,b0,b1): return max(0,max(a-b1,b0-a))
def minsq(px,py,b): return gap(px,b[0],b[1])**2+gap(py,b[2],b[3])**2
def far(px,py,b): return Ln*Ln*SC*SC < Ld*Ld*minsq(px,py,b)
def inq(px,py): return 0<=px<=SC and 0<=py<=SC
def convalid(b,px,py,nb):
    dxm=gap(px,b[0],b[1]); dym=gap(py,b[2],b[3]); T=Ln*Ln*SC*SC; D=Ld*Ld
    ok=(nb[0]<=b[0]) or (nb[0]<=px and T<=D*((px-nb[0])**2+dym**2))
    ok=ok and ((b[1]<=nb[1]) or (px<=nb[1] and T<=D*((nb[1]-px)**2+dym**2)))
    ok=ok and ((nb[2]<=b[2]) or (nb[2]<=py and T<=D*((py-nb[2])**2+dxm**2)))
    ok=ok and ((b[3]<=nb[3]) or (py<=nb[3] and T<=D*((nb[3]-py)**2+dxm**2)))
    return ok
ins=[]
for line in open(certf):
    t=line.split()
    if t[0]=='W': ins.append(('W',int(t[1]),int(t[2])))
    elif t[0]=='E': ins.append(('E',int(t[1])))
    elif t[0]=='C': ins.append(('C',int(t[1]),int(t[2]),int(t[3]),tuple(int(v) for v in t[4:8])))
    elif t[0]=='S': ins.append(('S',int(t[1]),int(t[2]),int(t[3])))
stack=[list(root)]; bad=0
for k,I in enumerate(ins):
    if not stack: print('stack empty early at',k); sys.exit(1)
    B=stack.pop()
    if I[0]=='W':
        if not (inq(I[1],I[2]) and all(far(I[1],I[2],B[j]) for j in range(6))): print('BAD W',k); sys.exit(1)
    elif I[0]=='E':
        b=B[I[1]]
        if not (b[1]<b[0] or b[3]<b[2]): print('BAD E',k); sys.exit(1)
    elif I[0]=='C':
        i,px,py,nb=I[1],I[2],I[3],I[4]
        if not (inq(px,py) and all(j==i or far(px,py,B[j]) for j in range(6)) and convalid(B[i],px,py,nb)): print('BAD C',k,I); sys.exit(1)
        B=list(B); B[i]=nb; stack.append(B)
    else:
        i,ax,m=I[1],I[2],I[3]; b=B[i]
        lo=(b[0],b[1],b[2],m) if ax else (b[0],m,b[2],b[3]); up=(b[0],b[1],m,b[3]) if ax else (m,b[1],b[2],b[3])
        B1=list(B); B1[i]=lo; B2=list(B); B2[i]=up
        stack.append(B2); stack.append(B1)
print('exact check OK' if not stack else 'stack not empty', len(ins), 'instructions')
def z(v):
    assert v>=0, v
    return str(v)
def lean(I):
    if I[0]=='W': return '.W %s %s'%(z(I[1]),z(I[2]))
    if I[0]=='E': return '.E %d'%I[1]
    if I[0]=='C': return '.C %d %s %s ⟨%s⟩'%(I[1],z(I[2]),z(I[3]),', '.join(z(v) for v in I[4]))
    return '.S %d %s %s'%(I[1],'true' if I[2] else 'false',z(I[3]))
CH=300
with open(outf,'w') as o:
    o.write('/-! ### Certificate %s: L = %d/%d (generated; checked by the kernel) -/\n\n'%(name,Ln,Ld))
    o.write('def %sRoot : Box6 :=\n  ⟨%s⟩\n\n'%(name,',\n    '.join('⟨%s⟩'%', '.join(z(v) for v in b) for b in root)))
    chunks=[ins[i:i+CH] for i in range(0,len(ins),CH)]
    for ci,ch in enumerate(chunks):
        o.write('noncomputable def %sC%d : List Ins := [\n  %s]\n\n'%(name,ci,',\n  '.join(lean(I) for I in ch)))
    o.write('noncomputable def %s : List Ins := %s\n\n'%(name,' ++ '.join('%sC%d'%(name,ci) for ci in range(len(chunks)))))
    o.write('theorem %sRoot_ok : rootOK %d %d %sRoot = true := by decide +kernel\n\n'%(name,Ln,Ld,name))
    o.write('set_option maxHeartbeats 0 in\ntheorem %s_ok : run (%d ^ 2 * SC ^ 2) (%d ^ 2) %s [%sRoot] = true := by decide +kernel\n\n'%(name,Ln,Ld,name,name))
