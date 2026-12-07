# Build the segmented, packed Lean certificate for the global localization (runP3), with exact re-checking.
# Usage: python3 -I emit3.py gen.pkl name out.lean [NSEG]
import sys, pickle
sys.setrecursionlimit(1000000)
sys.path.insert(0,'.'); sys.path.insert(0,'../lag')
from exact import *
import lagleaf
import os
RUN=sys.argv[1]; name=sys.argv[2]; outf=sys.argv[3]; NSEG=int(sys.argv[4]) if len(sys.argv)>4 else 8000
meta=pickle.load(open(os.path.join(RUN,'meta.pkl'),'rb'))
ROOT=[tuple(b) for b in meta['root']]; ACC=[[tuple(b) for b in A] for A in meta['acc']]
tasks={}
for fn in os.listdir(RUN):
    if fn.startswith('task') and fn.endswith('.pkl'):
        r=pickle.load(open(os.path.join(RUN,fn),'rb')); tasks[r['tid']]=r
stream=[]
def expand(tid):
    r=tasks[tid]   # KeyError here means the run is incomplete
    for I in r['ins']:
        if I[0]=='SEG': expand(I[1])
        else: stream.append(I)
expand(0)
print('total instructions',len(stream))
pos=0; cnt={}
def chk(c,msg):
    if not c: raise Exception('exact check failed: %s at %d'%(msg,pos))
def parse(B):
    global pos
    start=pos; pre=[]; B=list(B)
    while True:
        I=stream[pos]; pos+=1; cnt[I[0]]=cnt.get(I[0],0)+1
        if I[0]=='C':
            _,i,px,py,nb=I; chk(inQN(px,py) and othersFar(B,i,px,py) and conValid(B[i],px,py,nb),'C'); pre.append(I); B[i]=tuple(nb)
        elif I[0]=='W': chk(inQN(I[1],I[2]) and allFar(B,I[1],I[2]),'W'); return {'pre':pre,'end':I,'size':pos-start,'w':pos-start}
        elif I[0]=='E': chk(emptyN(B[I[1]]),'E'); return {'pre':pre,'end':I,'size':pos-start,'w':pos-start}
        elif I[0]=='N': chk(ancFar(I[1],B[I[1]]),'N'); return {'pre':pre,'end':I,'size':pos-start,'w':pos-start}
        elif I[0]=='R': chk(boxSub(B,ACC[I[1]]),'R'); return {'pre':pre,'end':I,'size':pos-start,'w':pos-start}
        elif I[0]=='L': chk(lagleaf.leafOK(TN_,TD_,toC(B),I[1])[0],'L'); return {'pre':pre,'end':I,'size':pos-start,'w':len(pre)+1+6*len(I[1])}
        else:
            _,i,ax,m=I; b=B[i]
            lo=(b[0],b[1],b[2],m) if ax else (b[0],m,b[2],b[3]); up=(b[0],b[1],m,b[3]) if ax else (m,b[1],b[2],b[3])
            B1=list(B); B1[i]=lo; B2=list(B); B2[i]=up
            l=parse(B1); r=parse(B2)
            return {'pre':pre,'end':I,'l':l,'r':r,'lbox':tuple(B1),'rbox':tuple(B2),'size':pos-start,'w':len(pre)+1+l['w']+r['w']}
TN_,TD_=Tn,Td
tree=parse(ROOT); assert pos==len(stream)
print('exact re-check OK',cnt)
def packC(ct):
    kind,fa,fb,fc,side,own,mu=ct; assert 0<mu<(1<<48)
    return kind|(fa<<2)|(fb<<5)|(fc<<8)|(side<<11)|(own<<13)|(mu<<16)
def pack(I):
    t=I[0]
    if t=='W': return 0|(I[1]<<4)|(I[2]<<36)
    if t=='E': return 1|(I[1]<<4)
    if t=='C': _,i,px,py,nb=I; return 2|(i<<4)|(px<<7)|(py<<39)|(nb[0]<<71)|(nb[1]<<103)|(nb[2]<<135)|(nb[3]<<167)
    if t=='S': return (4 if I[2] else 3)|(I[1]<<4)|(I[3]<<7)
    if t=='R': return 5|(I[1]<<4)
    if t=='N': return 6|(I[1]<<4)
    if t=='L':
        cs=I[1]; assert len(cs)<256; v=7|(len(cs)<<4)
        for k,ct in enumerate(cs): v|=packC(ct)<<(12+64*k)
        return v
def flat(node,out):
    for c in node['pre']: out.append(pack(c))
    out.append(pack(node['end']))
    if node['end'][0]=='S': flat(node['l'],out); flat(node['r'],out)
segs=[]
def skel(node,box,out):
    if node['w']<=NSEG and box is not None:
        lst=[]; flat(node,lst); segs.append((box,lst)); out.append(pack(('R',len(ACC)+len(segs)-1))); return
    for c in node['pre']: out.append(pack(c))
    out.append(pack(node['end']))
    if node['end'][0]=='S': skel(node['l'],node['lbox'],out); skel(node['r'],node['rbox'],out)
sk=[]; skel(tree,None,sk)
print('segments',len(segs),'skeleton length',len(sk),'max segment',max(len(l) for _,l in segs) if segs else 0)
def rbox(B): return '⟨'+', '.join('⟨%d, %d, %d, %d⟩'%tuple(b) for b in B)+'⟩'
CH=300
P='(%d ^ 2 * SC ^ 2) (%d ^ 2) (%d ^ 2) (%d ^ 2)'%(Ln,Ld,Ln,Ld)
with open(outf,'w') as o:
    o.write('/-! ## Global localization certificate %s (generated; %d instructions, %d segments)\n\nThreshold Rt2 = %d/%d.  Regions 0..%d are the acceptance boxes around the\nanchor-labeled Melissen--Schuur images; the skeleton additionally refers to the\nsegment boxes. -/\n\n'%(name,len(stream),len(segs),Ln,Ld,len(ACC)-1))
    o.write('def %sRoot : Box6 :=\n  %s\n\n'%(name,rbox(ROOT)))
    o.write('theorem %sRoot_ok : rootOK %d %d %sRoot = true := by decide +kernel\n\n'%(name,Ln,Ld,name))
    o.write('def %sAcc : List Box6 := [\n  %s]\n\n'%(name,',\n  '.join(rbox(A) for A in ACC)))
    def emit_list(base,lst):
        chunks=[lst[i:i+CH] for i in range(0,len(lst),CH)]
        for ci,ch in enumerate(chunks):
            o.write('noncomputable def %s_%d : List ℕ := [\n  %s]\n\n'%(base,ci,',\n  '.join(str(v) for v in ch)))
        o.write('noncomputable def %s : List ℕ := %s\n\n'%(base,' ++ '.join('%s_%d'%(base,ci) for ci in range(len(chunks))) if chunks else '[]'))
    for k,(B,lst) in enumerate(segs):
        o.write('def %sR%d : Box6 := %s\n\n'%(name,k,rbox(B)))
        emit_list('%sS%d'%(name,k),lst)
        o.write('set_option maxHeartbeats 0 in\ntheorem %sS%d_ok : runP3 %s %sAcc %sS%d [%sR%d] = true := by\n  decide +kernel\n\n'%(name,k,P,name,name,k,name,k))
    G=40
    groups=[list(range(i,min(i+G,len(segs)))) for i in range(0,len(segs),G)]
    for g,ks in enumerate(groups):
        o.write('def %sSegs%d : List Box6 := [%s]\n\n'%(name,g,', '.join('%sR%d'%(name,k) for k in ks)))
    nest='%sSegs%d'%(name,len(groups)-1)
    for g in range(len(groups)-2,-1,-1): nest='%sSegs%d ++ (%s)'%(name,g,nest)
    o.write('def %sSegs : List Box6 := %s\n\n'%(name,nest))
    emit_list('%sSkel'%name,sk)
    o.write('set_option maxHeartbeats 0 in\ntheorem %sSkel_ok : runP3 %s (%sAcc ++ %sSegs) %sSkel [%sRoot] = true := by\n  decide +kernel\n\n'%(name,P,name,name,name,name))
    for g,ks in enumerate(groups):
        o.write('theorem %sSegs%d_good (Goal : (Fin 6 → RealPoint) → Prop)\n    (hacc : ∀ A ∈ %sAcc, Good %d %d Goal A) : ∀ R ∈ %sSegs%d, Good %d %d Goal R := by\n  intro R hR\n  simp only [%sSegs%d, List.mem_cons, List.not_mem_nil, or_false] at hR\n  rcases hR with %s\n'%(name,g,name,Ln,Ld,name,g,Ln,Ld,name,g,' | '.join(['rfl']*len(ks))))
        for k in ks:
            o.write('  · exact runP3_sound %d %d (by norm_num) Goal _ hacc _ _ %sS%d_ok\n'%(Ln,Ld,name,k))
        o.write('\n')
    o.write("""/-- GLOBAL LOCALIZATION (conditional on the acceptance boxes).  If every acceptance
    box is good for `Goal`, then so is the anchor root box: every anchor-labeled
    covering of radius at most Rt2 satisfies `Goal`. -/
theorem %s_good (Goal : (Fin 6 → RealPoint) → Prop)
    (hacc : ∀ A ∈ %sAcc, Good %d %d Goal A) : Good %d %d Goal %sRoot := by
  have hsegs : ∀ R ∈ %sSegs, Good %d %d Goal R := by
    intro R hR
    unfold %sSegs at hR
"""%(name,name,Ln,Ld,Ln,Ld,name,name,Ln,Ld,name))
    for g in range(len(groups)-1):
        o.write('    rcases List.mem_append.mp hR with h | hR\n    · exact %sSegs%d_good Goal hacc R h\n'%(name,g))
    o.write('    exact %sSegs%d_good Goal hacc R hR\n'%(name,len(groups)-1))
    o.write("""  apply runP3_sound %d %d (by norm_num) Goal _ _ _ _ %sSkel_ok
  intro R hR
  rcases List.mem_append.mp hR with h | h
  · exact hacc R h
  · exact hsegs R h
"""%(Ln,Ld,name))
print('written',outf)
