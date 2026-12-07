"""Generate parts/D_root.lean and parts/E_stress.lean (own code, 2026-12-07; untrusted: Lean re-checks everything).

D_root: rational bounds for the root coordinates, the five equations at the root, the kernel interval check `rpos`
at the root box, and the exact candidate centers `Fs`.

E_stress (pattern of `Research/ExactOptimalityP8/generators/gen_stress.py`): the exact equilibrium stress of the
candidate.  Nine symmetric weights `wt2 … wt11`, written as products of factors that are positive at the root
(`pD1 pD2 pD3 pN1 pN2 pM9 pP5`, `1 - cS`, `2 uS - 1`, `aS`, `1 - uS`); they solve the equilibrium equations of the
contact structure with denominators cleared.  Each of the 22 equilibrium equations is an exact polynomial identity
modulo `g0` (lemmas `eqC*`, `eqK*`, by `linear_combination q * hg`).  The identity `stress_id`
`Σ w sqDist(W, G) = R6² Σ w + Σ w ‖(W - V) - (G - F)‖²` then holds for ALL centers `G` and moving contact points `W`
with the fixed boundary coordinates (proof with the weights as atoms), and `S1` follows.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pe import pe
from sysdef import system, centers, MID, RAD
HERE = os.path.dirname(os.path.abspath(__file__))
a, u, c, v, R = sp.symbols('a u c v R')
X5 = [a, u, c, v, R]
H = sp.Rational(1, 2)
E = system(X5)            # f1 f2 f3 f4 g
g = E[4]
F = centers(a, u, c, v)
NM = {a: 'aS', u: 'uS', c: 'cS', v: 'vS', R: 'R6'}

def lean_expr(e):
    e = sp.expand(e)
    if e == 0: return '0'
    P = sp.Poly(e, a, u, c, v, R)
    names = ['aS', 'uS', 'cS', 'vS', 'R6']
    terms = []
    for mon, co in P.terms():
        fac = []
        for nm, ex in zip(names, mon):
            if ex == 0: continue
            fac.append(nm if ex == 1 else '%s ^ %d' % (nm, ex))
        co = sp.Rational(co)
        cs = ('%d' % abs(co.p)) if co.q == 1 else '(%d / %d)' % (abs(co.p), co.q)
        body = ' * '.join(([cs] if (abs(co) != 1 or not fac) else []) + fac)
        terms.append(('-' if co < 0 else '+', body))
    out = ('-' if terms[0][0] == '-' else '') + terms[0][1]
    for sg, b in terms[1:]: out += ' %s %s' % (sg, b)
    return out

# ---------------- contact structure
VP = {'C11': ((1, 1), 'fix'), 'C00': ((0, 0), 'fix'), 'P1': ((2*a, 1), 'x'), 'P2': ((2*c - 1, 1), 'x'),
      'P5': ((1 - 2*a, 0), 'x'), 'P6': ((2 - 2*c, 0), 'x'), 'P8': ((0, 2*u - 1), 'y'), 'P9': ((1, 2 - 2*u), 'y'),
      'T11': ((a + H, H - u + v), 'xy'), 'T10': ((H - a, H + u - v), 'xy')}
ORDER = ['C11', 'C00', 'P1', 'P2', 'P5', 'P6', 'P8', 'P9', 'T11', 'T10']
PAIRS = [('C11', 2, 'wt2'), ('C00', 5, 'wt2'), ('P1', 0, 'wt3'), ('P1', 1, 'wt4'), ('P2', 1, 'wt5'),
         ('P2', 2, 'wt6'), ('P5', 3, 'wt3'), ('P5', 4, 'wt4'), ('P6', 4, 'wt5'), ('P6', 5, 'wt6'),
         ('P8', 0, 'wt3'), ('P8', 5, 'wt8'), ('P9', 3, 'wt3'), ('P9', 2, 'wt8'), ('T11', 1, 'wt9'),
         ('T11', 2, 'wt10'), ('T11', 4, 'wt11'), ('T10', 1, 'wt11'), ('T10', 4, 'wt9'), ('T10', 5, 'wt10')]
# witness (moving) points and their Lean coordinates
WT = {'C11': ('1', '1'), 'C00': ('0', '0'), 'P1': ('x1', '1'), 'P2': ('x2', '1'), 'P5': ('x5', '0'),
      'P6': ('x6', '0'), 'P8': ('0', 'y8'), 'P9': ('1', 'y9'), 'T11': ('s11.1', 's11.2'), 'T10': ('s10.1', 's10.2')}
WPT = {'C11': '(1, 1)', 'C00': '(0, 0)', 'P1': '(x1, 1)', 'P2': '(x2, 1)', 'P5': '(x5, 0)', 'P6': '(x6, 0)',
       'P8': '(0, y8)', 'P9': '(1, y9)', 'T11': 's11', 'T10': 's10'}
s11 = sp.symbols('s11x s11y'); s10 = sp.symbols('s10x s10y')
x1, x2, x5, x6, y8, y9 = sp.symbols('x1 x2 x5 x6 y8 y9')
WS = {'C11': (1, 1), 'C00': (0, 0), 'P1': (x1, 1), 'P2': (x2, 1), 'P5': (x5, 0), 'P6': (x6, 0), 'P8': (0, y8),
      'P9': (1, y9), 'T11': s11, 'T10': s10}
for k in ORDER:   # fixed coordinates of the witnesses agree with the contact points
    kind = VP[k][1]
    for cc in range(2):
        free = (kind == 'xy') or (kind == 'x' and cc == 0) or (kind == 'y' and cc == 1)
        if not free: assert sp.expand(WS[k][cc] - VP[k][0][cc]) == 0, (k, cc)

# ---------------- weights
D1 = 6*a*u - 3*a + 2*c*u + 2*c*v - 2*c - 2*u - 2*v + 2
D2 = 4*a*u - 2*a - 4*c*u - 4*c*v + 6*c + 2*u + 4*v - 5
D3 = 2*a - 2*c + 1
N1 = 2*a*u - a - 2*c*u + 2*c + 2*u - 2
N2 = 2*a*u - a + 2*c*u - 2*c*v - 2*u + 2*v
M9 = 4*a*u - 6*a - 4*c*u + 12*c*v - 6*c + 2*u - 8*v + 5
P5 = (8*a**3*u**2 - 8*a**3*u + 2*a**3 + 16*a**2*c*u**2 - 28*a**2*c*u + 10*a**2*c - 20*a**2*u**2 + 32*a**2*u
      - 11*a**2 - 24*a*c**2*u**2 + 44*a*c**2*u - 8*a*c**2*v**2 + 20*a*c**2*v - 32*a*c**2 + 36*a*c*u**2 + 4*a*c*u*v
      - 74*a*c*u + 16*a*c*v**2 - 42*a*c*v + 60*a*c - 12*a*u**2 - 4*a*u*v + 30*a*u - 8*a*v**2 + 22*a*v - 28*a
      - 32*c**3*u*v + 24*c**3*u + 32*c**3*v - 24*c**3 + 88*c**2*u*v - 68*c**2*u - 88*c**2*v + 68*c**2 - 80*c*u*v
      + 64*c*u + 80*c*v - 64*c + 24*u*v - 20*u - 24*v + 20)
W0 = {'wt2': -N1*N2*D2*D3, 'wt3': D1*D2*D3*(1 - c)*(2*u - 1), 'wt4': -2*a*D1*D2*(1 - c)*(2*u - 1),
      'wt5': -2*P5*(1 - c)*(2*u - 1), 'wt6': P5*(2*u - 1)*D3, 'wt8': 2*(1 - u)*D1*D2*D3*(1 - c),
      'wt9': N1*M9*D3*(1 - c)*(2*u - 1), 'wt10': 4*N1*N2*D3*(1 - c)*(2*u - 1), 'wt11': -N1*D2*D3*(1 - c)*(2*u - 1)}
FAC = {'pD1': D1, 'pD2': -D2, 'pD3': -D3, 'pN1': -N1, 'pN2': N2, 'pM9': M9, 'pP5': -P5}
FS = {k: sp.Symbol(k) for k in FAC}
WTXT = {'wt2': 'pN1 * pN2 * pD2 * pD3', 'wt3': 'pD1 * pD2 * pD3 * (1 - cS) * (2 * uS - 1)',
        'wt4': '2 * aS * pD1 * pD2 * (1 - cS) * (2 * uS - 1)', 'wt5': '2 * pP5 * (1 - cS) * (2 * uS - 1)',
        'wt6': 'pP5 * (2 * uS - 1) * pD3', 'wt8': '2 * (1 - uS) * pD1 * pD2 * pD3 * (1 - cS)',
        'wt9': 'pN1 * pM9 * pD3 * (1 - cS) * (2 * uS - 1)', 'wt10': '4 * pN1 * pN2 * pD3 * (1 - cS) * (2 * uS - 1)',
        'wt11': 'pN1 * pD2 * pD3 * (1 - cS) * (2 * uS - 1)'}
WPOS = {'wt2': 'mul_pos (mul_pos (mul_pos pN1_pos pN2_pos) pD2_pos) pD3_pos',
        'wt3': 'mul_pos (mul_pos (mul_pos (mul_pos pD1_pos pD2_pos) pD3_pos) c1_pos) u1_pos',
        'wt4': 'mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos aS_pos) pD1_pos) pD2_pos) c1_pos) u1_pos',
        'wt5': 'mul_pos (mul_pos (mul_pos two_pos pP5_pos) c1_pos) u1_pos',
        'wt6': 'mul_pos (mul_pos pP5_pos u1_pos) pD3_pos',
        'wt8': 'mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos u2_pos) pD1_pos) pD2_pos) pD3_pos) c1_pos',
        'wt9': 'mul_pos (mul_pos (mul_pos (mul_pos pN1_pos pM9_pos) pD3_pos) c1_pos) u1_pos',
        'wt10': 'mul_pos (mul_pos (mul_pos (mul_pos (mul_pos four_pos pN1_pos) pN2_pos) pD3_pos) c1_pos) u1_pos',
        'wt11': 'mul_pos (mul_pos (mul_pos (mul_pos pN1_pos pD2_pos) pD3_pos) c1_pos) u1_pos'}
loc = dict(FS); loc.update({'aS': a, 'uS': u, 'cS': c, 'vS': v, 'R6': R})
W = {}
for k, t in WTXT.items():
    ex = sp.sympify(t, locals=loc).subs({FS[f]: FAC[f] for f in FAC})
    assert sp.expand(ex - W0[k]) == 0, k
    W[k] = sp.expand(ex)
SUB = dict(zip(X5, MID))
for f in FAC: assert FAC[f].subs(SUB) > 0, f
for k in W: assert W[k].subs(SUB) > 0, k
assert 0 < MID[0] and MID[2] < 1 and 2*MID[1] - 1 > 0 and MID[1] < 1

def sub2(p, f): return (p[0] - f[0], p[1] - f[1])
def quot_g(e):
    e = sp.expand(e)
    if e == 0: return sp.Integer(0)
    qq, rr = sp.div(sp.Poly(e, a, u, c, v), sp.Poly(g, a, u, c, v))
    assert rr.is_zero, 'not divisible'
    return sp.expand(qq.as_expr())
CEN, CON = [], []
for i in range(6):
    for cc in range(2):
        prs = [(k, w) for (k, ii, w) in PAIRS if ii == i]
        CEN.append(('eqC%d_%d' % (i, cc), i, cc, prs, quot_g(sum(W[w] * sub2(VP[k][0], F[i])[cc] for k, w in prs))))
for k in ORDER:
    kind = VP[k][1]
    for cc in ([] if kind == 'fix' else ([0] if kind == 'x' else ([1] if kind == 'y' else [0, 1]))):
        prs = [(ii, w) for (kk, ii, w) in PAIRS if kk == k]
        CON.append(('eqK%s_%d' % (k, cc), k, cc, prs, quot_g(sum(W[w] * sub2(VP[k][0], F[ii])[cc] for ii, w in prs))))
CONTACT = []
for (k, i, w) in PAIRS:
    d = sp.expand((VP[k][0][0] - F[i][0])**2 + (VP[k][0][1] - F[i][1])**2 - R**2)
    for j in range(4):
        if sp.expand(d - E[j]) == 0: CONTACT.append(j); break
    else: raise SystemExit('contact %s %d not matched' % (k, i))

# ---- exact check of the stress identity (weights as symbols, equilibrium & contacts substituted)
Gs = [sp.symbols('G%dx G%dy' % (i, i)) for i in range(6)]
sqd = lambda p, q: (p[0] - q[0])**2 + (p[1] - q[1])**2
LHS = sum(W[w] * sqd(WS[k], Gs[i]) for (k, i, w) in PAIRS)
Sw = sum(W[w] for (k, i, w) in PAIRS)
Qs = sum(W[w] * sqd((WS[k][0] - VP[k][0][0], WS[k][1] - VP[k][0][1]), (Gs[i][0] - F[i][0], Gs[i][1] - F[i][1]))
         for (k, i, w) in PAIRS)
comb = 0
for j in range(4): comb += sum(W[w] for n, (k, i, w) in enumerate(PAIRS) if CONTACT[n] == j) * E[j]
for (nm, k, cc, prs, qq) in CON: comb += 2 * (WS[k][cc] - VP[k][0][cc]) * qq * g
for (nm, i, cc, prs, qq) in CEN: comb += -2 * (Gs[i][cc] - F[i][cc]) * qq * g
assert sp.expand(LHS - R**2 * Sw - Qs - comb) == 0
print('stress identity verified symbolically')

lo_hi = []
for i in range(5):
    lo_hi.append((sp.floor((MID[i] - RAD) * 10**16), sp.ceiling((MID[i] + RAD) * 10**16)))

# ================= D_root.lean
D = []
w = D.append
w('''/-!
# The root: bounds, equations, kernel interval checks at the root box, exact centers

`aS uS cS vS R6` are the coordinates of the unique root `xs` of `C0`.  The five equations hold exactly; the root box
gives 16-digit rational bounds.  `rpos` certifies a strict sign of a polynomial expression in the root coordinates by
kernel interval evaluation on the box `BB1`.  `Fs` are the six candidate centers (`F0 … F5` of `SPEC.md`).
Generated by `generators/gen_stress.py`.
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)
''')
names = ['aS', 'uS', 'cS', 'vS', 'R6']
for i, nm in enumerate(names):
    lo, hi = lo_hi[i]
    w('lemma %s_bd : (%d / 10 ^ 16 : ℝ) ≤ %s ∧ %s ≤ (%d / 10 ^ 16 : ℝ) := by' % (nm, lo, nm, nm, hi))
    w('  have h := ((mem_Bx_iff xs).1 xs_spec.1) %d' % i)
    w('  simp only [mQ] at h')
    w('  norm_num at h')
    w('  exact ⟨by unfold %s; linarith [h.1], by unfold %s; linarith [h.2]⟩\n' % (nm, nm))
w('lemma R6_pos : 0 < R6 := by linarith [R6_bd.1]\n')
fnames = ['f1', 'f2', 'f3', 'f4', 'g0']
hnames = ['hf1', 'hf2', 'hf3', 'hf4', 'hg']
for j in range(5):
    w('lemma %s : %s = 0 := by' % (hnames[j], lean_expr(E[j])))
    w('  have h : %s aS uS cS vS R6 = 0 := congrFun xs_spec.2 %d' % (fnames[j], j))
    w('  unfold %s at h' % fnames[j])
    w('  linear_combination h\n')
w('''/-- The root satisfies the interval list `BB1`. -/
lemma inB_xs : InB BB1 (env1 xs) := inB1 xs xs_spec.1

/-- Kernel interval certificate of a strict sign at the root. -/
lemma rpos (e : PE) (r : ℝ) (hr : e.ev (env1 xs) = r) (hc : e.posB BB1 = true) : 0 < r :=
  hr ▸ PE.posB_sound BB1 _ inB_xs e hc

/-! The six candidate centers (`F0 … F5` of `SPEC.md`). -/
noncomputable def F0 : RealPoint := (aS, uS)
noncomputable def F1 : RealPoint := (aS + cS - 1 / 2, vS)
noncomputable def F2 : RealPoint := (cS, 3 / 2 - uS)
noncomputable def F3 : RealPoint := (1 - aS, 1 - uS)
noncomputable def F4 : RealPoint := (3 / 2 - aS - cS, 1 - vS)
noncomputable def F5 : RealPoint := (1 - cS, uS - 1 / 2)
/-- The candidate configuration. -/
noncomputable def Fs : Fin 6 → RealPoint := ![F0, F1, F2, F3, F4, F5]

end P6E
''')
open(os.path.join(HERE, '..', 'parts', 'D_root.lean'), 'w').write('\n'.join(D))

# ================= E_stress.lean
S = []
w = S.append
w('''/-!
# E4a: the exact equilibrium stress of the candidate

Twenty weighted contact pairs (contact point, center): the corners `(1,1)`–`F2` and `(0,0)`–`F5`; the side tie points
`P1 = (2a, 1)` (`F0`, `F1`), `P2 = (2c - 1, 1)` (`F1`, `F2`), `P5 = (1 - 2a, 0)` (`F3`, `F4`), `P6 = (2 - 2c, 0)`
(`F4`, `F5`), `P8 = (0, 2u - 1)` (`F0`, `F5`), `P9 = (1, 2 - 2u)` (`F2`, `F3`); the triple points
`T11 = (a + 1/2, 1/2 - u + v)` (`F1`, `F2`, `F4`) and `T10 = (1/2 - a, 1/2 + u - v)` (`F1`, `F4`, `F5`).  The corners
`(0,1)` and `(1,0)` carry weight zero and are omitted.  The nine symmetric weights `wt2 … wt11` are products of
factors positive at the root (own derivation: the solution of the equilibrium equations with denominators cleared);
`g0 = 0` is exactly the solvability condition of the equilibrium system.  Consequently, for ANY centers `G` and ANY
moving contact points `W` with the fixed boundary coordinates,
`Σ w sqDist(W, G) = R6² Σ w + Σ w ‖(W - V) - (G - F)‖²` (`stress_id`), so the 20 contact inequalities
`sqDist ≤ s` force `R6² ≤ s` (`S1`).  Generated by `generators/gen_stress.py`.
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

/-! ## Factors of the weights and their signs at the root -/
''')
vidx = {a: 0, u: 1, c: 2, v: 3, R: 4}
for f in FAC:
    w('noncomputable def %s : ℝ := %s' % (f, lean_expr(FAC[f])))
w('')
for f in FAC:
    w('lemma %s_pos : 0 < %s :=' % (f, f))
    used = [NM[x] for x in X5 if FAC[f].has(x)]
    w('  rpos %s _ (by simp [PE.ev, env1, %s, %s]; ring) (by decide +kernel)\n' % (pe(FAC[f], X5, vidx), f, ', '.join(used)))
w('lemma aS_pos : 0 < aS := by linarith [aS_bd.1]')
w('lemma c1_pos : 0 < 1 - cS := by linarith [cS_bd.2]')
w('lemma u1_pos : 0 < 2 * uS - 1 := by linarith [uS_bd.1]')
w('lemma u2_pos : 0 < 1 - uS := by linarith [uS_bd.2]')
w('')
w('/-! ## The nine weights -/\n')
for k in WTXT: w('noncomputable def %s : ℝ := %s' % (k, WTXT[k]))
w('')
for k in WTXT: w('lemma %s_pos : 0 < %s := by\n  unfold %s\n  exact %s' % (k, k, k, WPOS[k]))
w('')
w('/-! ## The 22 equilibrium equations at the root (exact, modulo `g0`) -/\n')
VL = {k: (lean_expr(VP[k][0][0]), lean_expr(VP[k][0][1])) for k in ORDER}
FL = [(lean_expr(F[i][0]), lean_expr(F[i][1])) for i in range(6)]
import re
def defs_for(wns):
    ws = sorted(set(wns), key=lambda k: list(WTXT).index(k))
    fs = [f for f in FAC if any(re.search(r'\b%s\b' % f, WTXT[k]) for k in ws)]
    return ', '.join(ws + fs)
def eq_stmt_cen(i, cc, prs):
    return ' + '.join('%s * ((%s) - (%s))' % (wn, VL[k][cc], FL[i][cc]) for (k, wn) in prs)
def eq_stmt_con(k, cc, prs):
    return ' + '.join('%s * ((%s) - (%s))' % (wn, VL[k][cc], FL[ii][cc]) for (ii, wn) in prs)
for (nm, i, cc, prs, qq) in CEN:
    w('lemma %s : %s = 0 := by' % (nm, eq_stmt_cen(i, cc, prs)))
    w('  simp only [%s]' % defs_for([wn for k, wn in prs]))
    w('  linear_combination (%s) * hg\n' % lean_expr(qq))
for (nm, k, cc, prs, qq) in CON:
    w('lemma %s : %s = 0 := by' % (nm, eq_stmt_con(k, cc, prs)))
    w('  simp only [%s]' % defs_for([wn for ii, wn in prs]))
    w('  linear_combination (%s) * hg\n' % lean_expr(qq))

def wterm(k, i, wn): return '%s * sqDist %s (G %d)' % (wn, WPT[k], i)
def qterm(k, i, wn):
    return '%s * ((%s - (%s) - ((G %d).1 - (%s))) ^ 2 + (%s - (%s) - ((G %d).2 - (%s))) ^ 2)' % (
        wn, WT[k][0], VL[k][0], i, FL[i][0], WT[k][1], VL[k][1], i, FL[i][1])
SW = '(%s)' % ' + '.join(wn for (k, i, wn) in PAIRS)
args = '(G : Fin 6 → RealPoint) (x1 x2 x5 x6 y8 y9 : ℝ) (s11 s10 : RealPoint)'
lc = []
for j in range(4):
    ws = [wn for n, (k, i, wn) in enumerate(PAIRS) if CONTACT[n] == j]
    if ws: lc.append('(%s) * %s' % (' + '.join(ws), hnames[j]))
for (nm, k, cc, prs, qq) in CON:
    lc.append('(2 * (%s - (%s))) * %s' % (WT[k][cc], VL[k][cc], nm))
for (nm, i, cc, prs, qq) in CEN:
    lc.append('(-2 * ((G %d).%d - (%s))) * %s' % (i, cc + 1, FL[i][cc], nm))
w('/-- The stress identity: weighted contact distances = `R6² Σ w` + a weighted sum of squares. -/')
w('lemma stress_id %s :\n    %s\n    = R6 ^ 2 * %s\n    + (%s) := by' % (args, '\n    + '.join(wterm(*e) for e in PAIRS), SW,
                                                                     '\n    + '.join(qterm(*e) for e in PAIRS)))
w('  simp only [sqDist]')
w('  linear_combination %s\n' % '\n    + '.join(lc))
def chain(fn, items):
    t = items[0]
    for it in items[1:]: t = '(%s %s %s)' % (fn, t, it)
    return t
hyp = ['h%d' % n for n in range(len(PAIRS))]
w('/-- **S1.**  If moving contact points with the candidate\'s fixed boundary coordinates satisfy the 20 weighted contact\n'
  'inequalities `sqDist ≤ s` for arbitrary centers `G`, then `R6 ^ 2 ≤ s`. -/')
w('theorem S1 %s (s : ℝ)\n    %s :\n    R6 ^ 2 ≤ s := by' % (args, '\n    '.join('(%s : sqDist %s (G %d) ≤ s)' % (hyp[n], WPT[k], i)
                                                                for n, (k, i, wn) in enumerate(PAIRS))))
w('  have key := stress_id G x1 x2 x5 x6 y8 y9 s11 s10')
w('  have hQ : 0 ≤ (%s) :=\n    %s' % (' + '.join(qterm(*e) for e in PAIRS),
      chain('add_nonneg', ['(mul_nonneg %s_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))' % wn for k, i, wn in PAIRS])))
w('  have hS : %s ≤ %s :=\n    %s' % (' + '.join(wterm(*e) for e in PAIRS), ' + '.join('%s * s' % wn for k, i, wn in PAIRS),
      chain('add_le_add', ['(mul_le_mul_of_nonneg_left %s %s_pos.le)' % (hyp[n], wn) for n, (k, i, wn) in enumerate(PAIRS)])))
w('  have hSw : 0 < %s := by\n    linarith [%s]' % (SW, ', '.join('%s_pos' % k for k in WTXT)))
w('  have h3 : R6 ^ 2 * %s ≤ s * %s := by\n    have e : %s = s * %s := by ring\n    linarith' % (
    SW, SW, ' + '.join('%s * s' % wn for k, i, wn in PAIRS), SW))
w('  exact le_of_mul_le_mul_right h3 hSw')
w('\nend P6E\n')
open(os.path.join(HERE, '..', 'parts', 'E_stress.lean'), 'w').write('\n'.join(S))
print('wrote D_root.lean (%d bytes) and E_stress.lean (%d bytes)' % (sum(len(x) + 1 for x in D), sum(len(x) + 1 for x in S)))
