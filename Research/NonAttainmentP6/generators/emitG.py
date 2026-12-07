# Emit a runG certificate (Lean) from a laggen pickle.
import sys, pickle
d=pickle.load(open(sys.argv[1],'rb')); name=sys.argv[2]; out=sys.argv[3]
Ln,Ld=298727065,10**9
def box(B): return '⟨'+', '.join('⟨%d, %d, %d, %d⟩'%(B[2*m][0],B[2*m][1],B[2*m+1][0],B[2*m+1][1]) for m in range(6))+'⟩'
def ins(I):
    if I[0]=='S': _,f,a,m=I; return '.I (.S %d %s %d)'%(f,'true' if a==1 else 'false',m)
    if I[0]=='R': return '.R %d'%I[1]
    return '.L ['+', '.join('⟨%d, %d, %d, %d, %d, %d, %d⟩'%ct for ct in I[1])+']'
L=[]
L.append('/-- Root box of `%s` (dyadic, scale 2^30). -/\ndef %sRoot : Box6 := %s\n'%(name,name,box(d['root'])))
if d['acc'] is not None: L.append('/-- Acceptance box of `%s`. -/\ndef %sAcc : Box6 := %s\n'%(name,name,box(d['acc'])))
L.append('def %sIns : List Ins3 := [\n  '%name+',\n  '.join(ins(I) for I in d['ins'])+']\n')
regs='[%sAcc]'%name if d['acc'] is not None else '[]'
L.append('set_option maxHeartbeats 0 in\ntheorem %s_run : runG (%d ^ 2 * SC ^ 2) (%d ^ 2) (%d ^ 2) (%d ^ 2) %s %sIns [%sRoot] = true := by\n  decide +kernel\n'%(name,Ln,Ld,Ln,Ld,regs,name,name))
L.append('''/-- Every covering of radius at most 0.298727065 whose configuration lies in
    `%sRoot` satisfies any goal that holds on the acceptance box. -/
theorem %s_good (Goal : (Fin 6 → RealPoint) → Prop) %s:
    Good %d %d Goal %sRoot :=
  runG_sound %d %d (by norm_num) Goal %s %s %sIns [%sRoot] %s_run _ List.mem_cons_self
'''%(name,name,('(hacc : Good %d %d Goal %sAcc) '%(Ln,Ld,name)) if d['acc'] is not None else '',Ln,Ld,name,Ln,Ld,regs,
     ('(by intro R hR; simp at hR; subst hR; exact hacc)' if d['acc'] is not None else '(by simp)'),name,name,name))
open(out,'w').write('\n'.join(L))
print('instructions',len(d['ins']))
