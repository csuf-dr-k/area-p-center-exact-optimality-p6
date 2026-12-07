# Build segmented, packed Lean certificate from a genlb instruction stream (exactly re-checked).
import sys, math
from fractions import Fraction as Fr
sys.setrecursionlimit(1000000)
SC=1073741824
Ln,Ld=int(sys.argv[1]),int(sys.argv[2]); certf=sys.argv[3]; name=sys.argv[4]; outf=sys.argv[5]; NSEG=int(sys.argv[6]) if len(sys.argv)>6 else 8000
anch=[(Fr(0),Fr(0)),(Fr(1),Fr(0)),(Fr(0),Fr(2,3)),(Fr(1),Fr(2,3)),(Fr(1,2),Fr(1,3)),(Fr(1,2),Fr(1))]
L=Fr(Ln,Ld)
root=tuple((math.floor(SC*max(Fr(0),ax-L)),math.ceil(SC*min(Fr(1),ax+L)),math.floor(SC*max(Fr(0),ay-L)),math.ceil(SC*min(Fr(1),ay+L))) for ax,ay in anch)
T=Ln*Ln*SC*SC; D=Ld*Ld
def gap(a,b0,b1): return max(max(a-b1,0),max(b0-a,0))
def minsq(px,py,b): return gap(px,b[0],b[1])**2+gap(py,b[2],b[3])**2
def far(px,py,b): return T < D*minsq(px,py,b)
def inq(px,py): return px<=SC and py<=SC and px>=0 and py>=0
def convalid(b,px,py,nb):
    dxm=gap(px,b[0],b[1]); dym=gap(py,b[2],b[3])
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
# parse tree: node = (box, [C...], terminal or ('S',i,ax,m,left,right)), with exact checking
pos=0
def parse(B):
    global pos
    start=pos; cs=[]; B=list(B)
    while True:
        I=ins[pos]; pos+=1
        if I[0]=='C':
            i,px,py,nb=I[1],I[2],I[3],I[4]
            assert inq(px,py) and all(j==i or far(px,py,B[j]) for j in range(6)) and convalid(B[i],px,py,nb), ('BAD C',pos)
            cs.append(I); B[i]=nb
        elif I[0]=='W':
            assert inq(I[1],I[2]) and all(far(I[1],I[2],B[j]) for j in range(6)), ('BAD W',pos)
            return {'cs':cs,'end':I,'size':pos-start}
        elif I[0]=='E':
            b=B[I[1]]; assert b[1]<b[0] or b[3]<b[2], ('BAD E',pos)
            return {'cs':cs,'end':I,'size':pos-start}
        else:
            i,ax,m=I[1],I[2],I[3]; b=B[i]
            lo=(b[0],b[1],b[2],m) if ax else (b[0],m,b[2],b[3]); up=(b[0],b[1],m,b[3]) if ax else (m,b[1],b[2],b[3])
            B1=list(B); B1[i]=lo; B2=list(B); B2[i]=up
            l=parse(B1); r=parse(B2)
            return {'cs':cs,'end':I,'l':l,'r':r,'lbox':tuple(B1),'rbox':tuple(B2),'size':pos-start}
tree=parse(root); assert pos==len(ins); print('exact check OK',len(ins),'instructions')
def pack(I):
    if I[0]=='W': return 0|(I[1]<<6)|(I[2]<<38)
    if I[0]=='E': return 1|(I[1]<<3)
    if I[0]=='C': i,px,py,nb=I[1],I[2],I[3],I[4]; return 2|(i<<3)|(px<<6)|(py<<38)|(nb[0]<<70)|(nb[1]<<102)|(nb[2]<<134)|(nb[3]<<166)
    if I[0]=='S': return (4 if I[2] else 3)|(I[1]<<3)|(I[3]<<6)
    if I[0]=='X': return 5|(I[1]<<6)
def flat(node,out):
    for c in node['cs']: out.append(pack(c))
    out.append(pack(node['end']))
    if node['end'][0]=='S': flat(node['l'],out); flat(node['r'],out)
segs=[]  # (rootbox, packed list)
def skel(node,box,out):
    if node['size']<=NSEG and box is not None:
        lst=[]; flat(node,lst); segs.append((box,lst)); out.append(pack(('X',len(segs)-1))); return
    for c in node['cs']: out.append(pack(c))
    out.append(pack(node['end']))
    if node['end'][0]=='S': skel(node['l'],node['lbox'],out); skel(node['r'],node['rbox'],out)
sk=[]; skel(tree,None,sk)
print('segments',len(segs),'skeleton length',len(sk),'max seg',max(len(l) for _,l in segs) if segs else 0)
def rbox(B): return '⟨'+', '.join('⟨%d, %d, %d, %d⟩'%b for b in B)+'⟩'
CH=1000
with open(outf,'w') as o:
    o.write('/-! ### Segmented certificate %s: L = %d/%d (%d instructions, %d segments) -/\n\n'%(name,Ln,Ld,len(ins),len(segs)))
    o.write('def %sRoot : Box6 :=\n  %s\n\n'%(name,rbox(root)))
    o.write('theorem %sRoot_ok : rootOK %d %d %sRoot = true := by decide +kernel\n\n'%(name,Ln,Ld,name))
    def emit_list(base,lst):
        chunks=[lst[i:i+CH] for i in range(0,len(lst),CH)]
        for ci,ch in enumerate(chunks):
            o.write('noncomputable def %s_%d : List ℕ := [\n  %s]\n\n'%(base,ci,',\n  '.join(str(v) for v in ch)))
        o.write('noncomputable def %s : List ℕ := %s\n\n'%(base,' ++ '.join('%s_%d'%(base,ci) for ci in range(len(chunks))) if chunks else '[]'))
    for k,(B,lst) in enumerate(segs):
        o.write('def %sR%d : Box6 := %s\n\n'%(name,k,rbox(B)))
        emit_list('%sS%d'%(name,k),lst)
        o.write('set_option maxHeartbeats 0 in\ntheorem %sS%d_ok : runP (%d ^ 2 * SC ^ 2) (%d ^ 2) [] %sS%d [%sR%d] = true := by decide +kernel\n\n'%(name,k,Ln,Ld,name,k,name,k))
    o.write('def %sSubs : List Box6 := [%s]\n\n'%(name,', '.join('%sR%d'%(name,k) for k in range(len(segs)))))
    o.write('theorem %sSubs_ok : ∀ B ∈ %sSubs, Infeasible %d %d B := by\n  intro B hB\n  simp only [%sSubs, List.mem_cons, List.not_mem_nil, or_false] at hB\n  rcases hB with %s\n'%(name,name,Ln,Ld,name,' | '.join(['rfl']*len(segs))))
    for k in range(len(segs)):
        o.write('  · exact infeasible_of_seg %d %d (by norm_num) _ _ %sS%d_ok\n'%(Ln,Ld,name,k))
    o.write('\n')
    emit_list('%sSkel'%name,sk)
    o.write('set_option maxHeartbeats 0 in\ntheorem %sSkel_ok : runP (%d ^ 2 * SC ^ 2) (%d ^ 2) %sSubs %sSkel [%sRoot] = true := by decide +kernel\n\n'%(name,Ln,Ld,name,name,name))
print('written',outf)
