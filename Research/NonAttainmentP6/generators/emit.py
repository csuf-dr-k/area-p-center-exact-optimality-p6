import pickle
from fractions import Fraction as Fr
FR,wits,contacts=pickle.load(open('wits.pkl','rb')); C=pickle.load(open('cert.pkl','rb'))
def q(x):
    x=Fr(x)
    if x.denominator==1: return '(%d : ℚ)'%x.numerator
    return '(%d/%d : ℚ)'%(x.numerator,x.denominator)
def vec(u): return '![' + ', '.join(q(x) for x in u) + ']'
def mat(M): return '![' + ',\n      '.join(vec(r) for r in M) + ']'
out=[]
out.append('/-! ## The Melissen--Schuur local certificate (generated; kernel-checked) -/\n')
out.append('def msLocal : LocalCert where')
out.append('  Fr := ![' + ', '.join('(%s, %s)'%(q(a),q(b)) for a,b in FR) + ']')
ws=[]
for w in wits:
    ws.append('⟨%s, %s,\n      %s,\n      %s,\n      %s,\n      %s⟩'%(q(w['v0']),q(w['v1']),vec(w['A0']),vec(w['A1']),mat(w['T0']),mat(w['T1'])))
out.append('  wit := ![' + ',\n    '.join(ws) + ']')
out.append('  own := ![' + ', '.join(str(m) for m in C['own']) + ']')
out.append('  mu := ' + vec(C['mu']))
out.append('  rho := ' + q(C['RHO']))
out.append('  alpha := ![' + ', '.join('![' + ', '.join(vec(C['alpha'][k][m]) for m in range(6)) + ']' for k in range(12)) + ']')
out.append('  s := ![' + ', '.join(vec(C['s'][k]) for k in range(12)) + ']')
out.append('  kap := ' + vec(C['kap']))
out.append('  beta := ![' + ', '.join(vec(C['beta'][k]) for k in range(12)) + ']')
out.append('  nu := ![' + ', '.join(vec(C['nu'][k]) for k in range(12)) + ']')
out.append('  Del := ' + vec(C['Del']))
out.append('  aw := ![' + ', '.join(vec(C['aw'][k]) for k in range(12)) + ']')
out.append('  L := ' + mat(C['L']))
out.append('  D := ' + vec(C['D']))
out.append('  lam := ' + q(C['LAM']))
out.append('  eps := ' + q(C['EPS']))
out.append('  betaG := ' + q(C['betaG']))
out.append('')
out.append('set_option maxHeartbeats 0 in\ntheorem msLocal_ok : msLocal.check = true := by decide +kernel\n')
open('msLocal.lean','w').write('\n'.join(out)+'\n')
print(len('\n'.join(out)), 'Cfin', float(C['Cfin']), 'lamfin', float(C['lamfin']))
