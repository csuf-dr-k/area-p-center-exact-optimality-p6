"""Generate parts/I_cover.lean: E3, the exact covering of the closed unit square by the six disks of radius R6
centered at the candidate Fs (own code, 2026-12-07; untrusted: Lean re-checks everything).

Method (as in Research/QinghuaExactOptimality, but with real algebraic data): a point x of the square lies in the
clipped Voronoi cell of a nearest center F_i.  Each cell is a convex polygon (vertices in counter-clockwise order);
every polygon edge lies on a constraint line (a side of the square, or the bisector of F_i and a neighbour F_j), so
x is left of every edge (`edge_x0 … edge_y1`, `edge_bis`, from QH `edge_of_con`).  The fan lemma (QH `fan`) and the
barycentric identity then give sqDist x F_i ≤ R6² from the vertex bounds.  All vertices except the two interior
circumcenters V015 = circ F0 F1 F5 and V234 = circ F2 F3 F4 are contact points at distance exactly R6 (equations
f1 … f4).  Strict signs (edge orientations, fan triangles, the circumcenter radii) are kernel interval checks at the
root box (`rpos`); conditions involving a circumcenter are first multiplied by its denominator.
"""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from pe import pe
from sysdef import system, MID
HERE = os.path.dirname(os.path.abspath(__file__))
a, u, c, v, R = sp.symbols('a u c v R')
X5 = [a, u, c, v, R]
vidx = {a: 0, u: 1, c: 2, v: 3, R: 4}
E = system(X5)
SUB = dict(zip(X5, MID))
LOC = {'aS': a, 'uS': u, 'cS': c, 'vS': v, 'R6': R}
ROOTN = ['aS', 'uS', 'cS', 'vS', 'R6']

def lean_expr(e):
    e = sp.expand(e)
    if e == 0: return '0'
    P = sp.Poly(e, a, u, c, v, R)
    terms = []
    for mon, co in P.terms():
        fac = []
        for nm, ex in zip(ROOTN, mon):
            if ex == 0: continue
            fac.append(nm if ex == 1 else '%s ^ %d' % (nm, ex))
        co = sp.Rational(co)
        cs = ('%d' % abs(co.p)) if co.q == 1 else '(%d / %d)' % (abs(co.p), co.q)
        body = ' * '.join(([cs] if (abs(co) != 1 or not fac) else []) + fac)
        terms.append(('-' if co < 0 else '+', body))
    out = ('-' if terms[0][0] == '-' else '') + terms[0][1]
    for sg, b in terms[1:]: out += ' %s %s' % (sg, b)
    return out

def S(t, extra=None):
    loc = dict(LOC)
    if extra: loc.update(extra)
    return sp.sympify(t.replace('.1', '_1').replace('.2', '_2'), locals=loc)

# centers: exact texts of the defs in D_root.lean
FT = [('aS', 'uS'), ('aS + cS - 1 / 2', 'vS'), ('cS', '3 / 2 - uS'), ('1 - aS', '1 - uS'), ('3 / 2 - aS - cS', '1 - vS'),
      ('1 - cS', 'uS - 1 / 2')]
FS = [(S(x), S(y)) for x, y in FT]
# vertices: name -> (x text, y text)
VT = {'vC00': ('0', '0'), 'vC10': ('1', '0'), 'vC01': ('0', '1'), 'vC11': ('1', '1'), 'vP1': ('2 * aS', '1'),
      'vP2': ('2 * cS - 1', '1'), 'vP5': ('1 - 2 * aS', '0'), 'vP6': ('2 - 2 * cS', '0'), 'vP8': ('0', '2 * uS - 1'),
      'vP9': ('1', '2 - 2 * uS'), 'vT11': ('aS + 1 / 2', '1 / 2 - uS + vS'), 'vT10': ('1 / 2 - aS', '1 / 2 + uS - vS')}
CIRC = {'V015': (0, 1, 5), 'V234': (2, 3, 4)}
VS = {k: (S(x), S(y)) for k, (x, y) in VT.items()}
CS = {}   # circ data: name -> dict
for nm, (p, q, r) in CIRC.items():
    (px, py), (qx, qy), (rx, ry) = FS[p], FS[q], FS[r]
    D = sp.expand(2 * ((qx - px) * (ry - py) - (qy - py) * (rx - px)))
    Aq = (qx ** 2 + qy ** 2) - (px ** 2 + py ** 2); Ar = (rx ** 2 + ry ** 2) - (px ** 2 + py ** 2)
    N1 = sp.expand(Aq * (ry - py) - Ar * (qy - py)); N2 = sp.expand((qx - px) * Ar - (rx - px) * Aq)
    s1, s2 = sp.symbols('%s_1 %s_2' % (nm, nm))
    CS[nm] = dict(p=p, q=q, r=r, D=D, N1=N1, N2=N2, sym=(s1, s2), sign=1 if D.subs(SUB) > 0 else -1)
    VT[nm] = ('%s.1' % nm, '%s.2' % nm)
    VS[nm] = (s1, s2)
CSYM = {}
for nm in CS: CSYM['%s_1' % nm] = CS[nm]['sym'][0]; CSYM['%s_2' % nm] = CS[nm]['sym'][1]

def numval(e):
    sub = dict(SUB)
    for nm, d in CS.items():
        Dv = d['D'].subs(SUB)
        sub[d['sym'][0]] = d['N1'].subs(SUB) / Dv; sub[d['sym'][1]] = d['N2'].subs(SUB) / Dv
    return sp.sympify(e).subs(sub)

CELLS = {0: ['vP8', 'V015', 'vP1', 'vC01'], 1: ['V015', 'vT10', 'vT11', 'vP2', 'vP1'],
         2: ['vT11', 'V234', 'vP9', 'vC11', 'vP2'], 3: ['vP5', 'vC10', 'vP9', 'V234'],
         4: ['vP6', 'vP5', 'V234', 'vT11', 'vT10'], 5: ['vC00', 'vP6', 'vT10', 'V015', 'vP8']}

def P(t): return '(%s)' % t
def orient_txt(A, B, C):
    (ax, ay), (bx, by), (cx, cy) = VT[A], VT[B], VT[C]
    return '(%s - %s) * (%s - %s) - (%s - %s) * (%s - %s)' % (P(bx), P(ax), P(cy), P(ay), P(by), P(ay), P(cx), P(ax))
def orient_sym(A, B, C):
    (ax, ay), (bx, by), (cx, cy) = VS[A], VS[B], VS[C]
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
def hd_bis_txt(A, B, i, j):
    (ax, ay), (bx, by) = VT[A], VT[B]
    return '-(%s - %s) * (2 * (%s - %s)) + (%s - %s) * (2 * (%s - %s))' % (
        P(by), P(ay), P(FT[i][0]), P(FT[j][0]), P(bx), P(ax), P(FT[i][1]), P(FT[j][1]))
def hd_bis_sym(A, B, i, j):
    (ax, ay), (bx, by) = VS[A], VS[B]
    return -(by - ay) * (2 * (FS[i][0] - FS[j][0])) + (bx - ax) * (2 * (FS[i][1] - FS[j][1]))
SIDE = {'x0': ('edge_x0', lambda A, B: ('%s - %s' % (P(VT[A][1]), P(VT[B][1])), VS[A][1] - VS[B][1]), 'hx0'),
        'x1': ('edge_x1', lambda A, B: ('%s - %s' % (P(VT[B][1]), P(VT[A][1])), VS[B][1] - VS[A][1]), 'hx1'),
        'y0': ('edge_y0', lambda A, B: ('%s - %s' % (P(VT[B][0]), P(VT[A][0])), VS[B][0] - VS[A][0]), 'hy0'),
        'y1': ('edge_y1', lambda A, B: ('%s - %s' % (P(VT[A][0]), P(VT[B][0])), VS[A][0] - VS[B][0]), 'hy1')}
SIDEFIX = {'x0': (0, 0), 'x1': (0, 1), 'y0': (1, 0), 'y1': (1, 1)}

def tight(nm, i):
    """constraints tight at vertex nm for cell i (numerically)"""
    x, y = numval(VS[nm][0]), numval(VS[nm][1])
    out = []
    tol = sp.Rational(1, 10 ** 30)
    if abs(x) < tol: out.append('x0')
    if abs(x - 1) < tol: out.append('x1')
    if abs(y) < tol: out.append('y0')
    if abs(y - 1) < tol: out.append('y1')
    for j in range(6):
        if j == i: continue
        dd = ((x - numval(FS[j][0])) ** 2 + (y - numval(FS[j][1])) ** 2) - ((x - numval(FS[i][0])) ** 2 + (y - numval(FS[i][1])) ** 2)
        assert dd > -tol, ('vertex not in cell', nm, i, j, float(dd))
        if abs(dd) < tol: out.append(j)
    return out

# ---- contact distances: (vertex, center) -> index of equation f_k with sqDist - R^2 = f_k
def contact_eq(nm, i):
    d = sp.expand((VS[nm][0] - FS[i][0]) ** 2 + (VS[nm][1] - FS[i][1]) ** 2 - R ** 2)
    for k in range(4):
        if sp.expand(d - E[k]) == 0: return k
    raise SystemExit('no equation for %s %d' % (nm, i))

L = []
w = L.append
w('''/-!
# E3: the six disks of radius `R6` centered at `Fs` cover the closed unit square

A point `x` of the square lies in the clipped Voronoi cell of a nearest center `F i`.  Each cell is a convex polygon
whose edges lie on constraint lines (a side of the square or a bisector), so `x` is left of every edge; the fan lemma
and the barycentric identity give `sqDist x (F i) ≤ R6 ^ 2` from the vertex bounds.  The vertices are the corners,
the side tie points `vP1 … vP9`, the triple points `vT11`, `vT10` (all at distance exactly `R6` from their owners:
equations `f1 … f4`) and the interior circumcenters `V015 = circ F0 F1 F5`, `V234 = circ F2 F3 F4` (distance
`< R6`).  Strict signs are kernel interval checks at the root (`rpos`); a condition involving a circumcenter is first
multiplied by its denominator (`pos_lin`, `le_of_scaled`).  Generated by `generators/gen_cover.py`.
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

/-! ## Edge lemmas -/

lemma edge_x0 (a b x : RealPoint) (ha : a.1 = 0) (hb : b.1 = 0) (hd : 0 < a.2 - b.2) (hx : 0 ≤ x.1) :
    0 ≤ orient a b x := by
  have e : orient a b x = (a.2 - b.2) * x.1 := by unfold orient; rw [ha, hb]; ring
  rw [e]; exact mul_nonneg hd.le hx

lemma edge_x1 (a b x : RealPoint) (ha : a.1 = 1) (hb : b.1 = 1) (hd : 0 < b.2 - a.2) (hx : x.1 ≤ 1) :
    0 ≤ orient a b x := by
  have e : orient a b x = (b.2 - a.2) * (1 - x.1) := by unfold orient; rw [ha, hb]; ring
  rw [e]; exact mul_nonneg hd.le (by linarith)

lemma edge_y0 (a b x : RealPoint) (ha : a.2 = 0) (hb : b.2 = 0) (hd : 0 < b.1 - a.1) (hx : 0 ≤ x.2) :
    0 ≤ orient a b x := by
  have e : orient a b x = (b.1 - a.1) * x.2 := by unfold orient; rw [ha, hb]; ring
  rw [e]; exact mul_nonneg hd.le hx

lemma edge_y1 (a b x : RealPoint) (ha : a.2 = 1) (hb : b.2 = 1) (hd : 0 < a.1 - b.1) (hx : x.2 ≤ 1) :
    0 ≤ orient a b x := by
  have e : orient a b x = (a.1 - b.1) * (1 - x.2) := by unfold orient; rw [ha, hb]; ring
  rw [e]; exact mul_nonneg hd.le (by linarith)

/-- An edge on the bisector of `Fi` and `Fj`, traversed with the cell of `Fi` on its left. -/
lemma edge_bis (a b x Fi Fj : RealPoint) (ha : sqDist a Fi = sqDist a Fj) (hb : sqDist b Fi = sqDist b Fj)
    (hd : 0 < -(b.2 - a.2) * (2 * (Fi.1 - Fj.1)) + (b.1 - a.1) * (2 * (Fi.2 - Fj.2)))
    (hx : sqDist x Fi ≤ sqDist x Fj) : 0 ≤ orient a b x := by
  unfold sqDist at ha hb hx
  refine edge_of_con a b x (2 * (Fi.1 - Fj.1), 2 * (Fi.2 - Fj.2))
    ((Fj.1 ^ 2 + Fj.2 ^ 2) - (Fi.1 ^ 2 + Fi.2 ^ 2)) ?_ ?_ hd ?_
  · dsimp only
    linear_combination -ha
  · dsimp only
    linear_combination hb - ha
  · dsimp only
    linarith

/-! ## Clearing a denominator -/

lemma pos_lin (V : RealPoint) (D N1 N2 α β γ : ℝ) (h1 : V.1 * D = N1) (h2 : V.2 * D = N2) (hD : 0 < D)
    (hP : 0 < α * N1 + β * N2 + γ * D) : 0 < α * V.1 + β * V.2 + γ := by
  have e : D * (α * V.1 + β * V.2 + γ) = α * N1 + β * N2 + γ * D := by
    linear_combination α * h1 + β * h2
  by_contra h
  have h' := not_lt.1 h
  nlinarith

lemma pos_lin' (V : RealPoint) (D N1 N2 α β γ : ℝ) (h1 : V.1 * D = N1) (h2 : V.2 * D = N2) (hD : 0 < -D)
    (hP : 0 < -(α * N1 + β * N2 + γ * D)) : 0 < α * V.1 + β * V.2 + γ := by
  have e : D * (α * V.1 + β * V.2 + γ) = α * N1 + β * N2 + γ * D := by
    linear_combination α * h1 + β * h2
  by_contra h
  have h' := not_lt.1 h
  nlinarith

lemma le_of_scaled (D s ρ P : ℝ) (hD : D ≠ 0) (e : D ^ 2 * (ρ - s) = P) (hP : 0 < P) : s ≤ ρ := by
  have hD2 : 0 < D ^ 2 := lt_of_le_of_ne (sq_nonneg D) (Ne.symm (pow_ne_zero 2 hD))
  by_contra h
  have h' := not_le.1 h
  nlinarith

/-! ## Vertices -/
''')
for k, (x, y) in VT.items():
    if k in CS: continue
    w('noncomputable def %s : RealPoint := (%s, %s)' % (k, x, y))
for nm, d in CS.items():
    w('noncomputable def %s : RealPoint := circ F%d F%d F%d' % (nm, d['p'], d['q'], d['r']))
w('')

nconds = [0]
def rootvars(txt): return [n for n in ROOTN if re.search(r'\b%s\b' % n, txt)]
def rpos_term(expr_sym, txt):
    """term proving 0 < txt, txt polynomial in the root coordinates (expr_sym its sympy value)"""
    ex = sp.expand(expr_sym)
    assert ex.free_symbols <= set(X5), ex.free_symbols
    assert ex.subs(SUB) > 0, ('sign', txt)
    nconds[0] += 1
    if not ex.free_symbols:
        return '(by norm_num)'
    rv = rootvars(txt)
    pet = pe(ex, X5, vidx)
    lem = ['List.getD_cons_succ'] if re.search(r'\.var [1-9]', pet) else []
    lem.append('List.getD_cons_zero')
    return '(rpos %s _ (by simp only [PE.ev, env1, %s, %s]; ring) (by decide +kernel))' % (pet, ', '.join(lem), ', '.join(rv))

def sign_lemma(name, txt, sym):
    """lemma name : 0 < txt; sym may contain circumcenter coordinate symbols (linearly)"""
    val = numval(sym)
    assert val > 0, ('negative', name, float(val))
    cs = [nm for nm in CS if (sp.sympify(sym).has(CS[nm]['sym'][0]) or sp.sympify(sym).has(CS[nm]['sym'][1]))]
    if not cs:
        w('lemma %s : 0 < %s :=\n  %s\n' % (name, txt, rpos_term(sym, txt)))
        return
    assert len(cs) == 1
    nm = cs[0]; d = CS[nm]; s1, s2 = d['sym']
    poly = sp.Poly(sp.expand(sym), s1, s2)
    assert poly.total_degree() <= 1
    al = poly.coeff_monomial(s1); be = poly.coeff_monomial(s2); ga = poly.coeff_monomial(1)
    Pexp = sp.expand(al * d['N1'] + be * d['N2'] + ga * d['D'])
    Dt, N1t, N2t = lean_expr(d['D']), lean_expr(d['N1']), lean_expr(d['N2'])
    rt = '%s * %s + %s * %s + %s * %s' % (P(lean_expr(al)), P(N1t), P(lean_expr(be)), P(N2t), P(lean_expr(ga)), P(Dt))
    w('lemma %s : 0 < %s := by' % (name, txt))
    w('  have e : %s = %s * %s.1 + %s * %s.2 + %s := by ring' % (txt, P(lean_expr(al)), nm, P(lean_expr(be)), nm, P(lean_expr(ga))))
    w('  rw [e]')
    if d['sign'] == 1:
        w('  exact pos_lin %s _ _ _ _ _ _ %s_1 %s_2 s%s %s\n' % (nm, nm, nm, nm, rpos_term(Pexp, rt)))
    else:
        w('  exact pos_lin\' %s _ _ _ _ _ _ %s_1 %s_2 s%s %s\n' % (nm, nm, nm, nm, rpos_term(-Pexp, '-(%s)' % rt)))

# circumcenter facts
w('/-! ## The interior circumcenters -/\n')
for nm, d in CS.items():
    p, q, r = d['p'], d['q'], d['r']
    Dt, N1t, N2t = lean_expr(d['D']), lean_expr(d['N1']), lean_expr(d['N2'])
    fargs = 'F%d F%d F%d' % (p, q, r)
    fdefs = 'F%d, F%d, F%d' % tuple(sorted({p, q, r}))
    w('lemma cD_%s : cD %s = %s := by\n  simp only [cD, %s]\n  ring' % (nm, fargs, Dt, fdefs))
    w('lemma cNx_%s : cNx %s = %s := by\n  simp only [cNx, cA, %s]\n  ring' % (nm, fargs, N1t, fdefs))
    w('lemma cNy_%s : cNy %s = %s := by\n  simp only [cNy, cA, %s]\n  ring' % (nm, fargs, N2t, fdefs))
    sD = d['sign']
    w('lemma s%s : 0 < %s :=\n  %s' % (nm, Dt if sD == 1 else '-(%s)' % Dt, rpos_term(sD * d['D'], Dt)))
    w('lemma ne_%s : cD %s ≠ 0 := by\n  rw [cD_%s]\n  intro h\n  linarith [s%s]' % (nm, fargs, nm, nm))
    w('lemma %s_1 : %s.1 * %s = %s := by\n  have h := circ_1 %s ne_%s\n  rw [cD_%s, cNx_%s] at h\n  exact h'
      % (nm, nm, P(Dt), P(N1t), fargs, nm, nm, nm))
    w('lemma %s_2 : %s.2 * %s = %s := by\n  have h := circ_2 %s ne_%s\n  rw [cD_%s, cNy_%s] at h\n  exact h'
      % (nm, nm, P(Dt), P(N2t), fargs, nm, nm, nm))
    w('lemma %s_q : sqDist %s F%d = sqDist %s F%d := circ_eq_q %s (orient_ne %s ne_%s)' % (nm, nm, p, nm, q, fargs, fargs, nm))
    w('lemma %s_r : sqDist %s F%d = sqDist %s F%d := circ_eq_r %s (orient_ne %s ne_%s)' % (nm, nm, p, nm, r, fargs, fargs, nm))
    # radius bound at p
    s1, s2 = d['sym']; fx, fy = FS[p]; D = d['D']; N1 = d['N1']; N2 = d['N2']
    Pq = sp.expand(D ** 2 * R ** 2 - (N1 - fx * D) ** 2 - (N2 - fy * D) ** 2)
    lhs = D ** 2 * (R ** 2 - ((s1 - fx) ** 2 + (s2 - fy) ** 2))
    c1 = -(s1 * D + N1 - 2 * fx * D); c2 = -(s2 * D + N2 - 2 * fy * D)
    assert sp.expand(lhs - Pq - c1 * (s1 * D - N1) - c2 * (s2 * D - N2)) == 0
    fxt, fyt = FT[p]
    c1t = '-(%s.1 * %s + %s - 2 * %s * %s)' % (nm, P(Dt), P(N1t), P(fxt), P(Dt))
    c2t = '-(%s.2 * %s + %s - 2 * %s * %s)' % (nm, P(Dt), P(N2t), P(fyt), P(Dt))
    Pt_ = lean_expr(Pq)
    w('set_option maxRecDepth 8000 in')
    w('lemma d%s : sqDist %s F%d ≤ R6 ^ 2 := by' % (nm, nm, p))
    w('  have e : %s ^ 2 * (R6 ^ 2 - ((%s.1 - %s) ^ 2 + (%s.2 - %s) ^ 2)) = %s := by' % (P(Dt), nm, P(fxt), nm, P(fyt), Pt_))
    w('    linear_combination (%s) * %s_1 + (%s) * %s_2' % (c1t, nm, c2t, nm))
    w('  exact le_of_scaled %s _ _ _ (by rw [← cD_%s]; exact ne_%s) e %s\n' % (P(Dt), nm, nm, rpos_term(Pq, Pt_)))
    print(nm, 'D sign', sD, 'radius margin', float(Pq.subs(SUB) / (D.subs(SUB) ** 2)))

# vertex–center distance facts
w('/-! ## Contact distances -/\n')
DIST = {}
def dist_name(nm, i): return 'd_%s_%d' % (nm, i)
def need_dist(nm, i):
    key = (nm, i)
    if key in DIST: return DIST[key]
    if nm in CS:
        d = CS[nm]; p = d['p']
        eqv = {p: None, d['q']: '%s_q' % nm, d['r']: '%s_r' % nm}
        if i == p: DIST[key] = ('le', 'd%s' % nm)
        else:
            w('lemma %s : sqDist %s F%d ≤ R6 ^ 2 := by\n  rw [← %s]\n  exact d%s' % (dist_name(nm, i), nm, i, eqv[i], nm))
            DIST[key] = ('le', dist_name(nm, i))
        return DIST[key]
    k = contact_eq(nm, i)
    (x, y), (fx, fy) = VT[nm], FT[i]
    w('lemma %s : (%s - %s) ^ 2 + (%s - %s) ^ 2 = R6 ^ 2 := by\n  linear_combination hf%d'
      % (dist_name(nm, i), P(x), P(fx), P(y), P(fy), k + 1))
    DIST[key] = ('eq', dist_name(nm, i))
    return DIST[key]
def bis_eq(nm, i, j):
    """term : sqDist nm Fi = sqDist nm Fj"""
    if nm in CS:
        d = CS[nm]; p = d['p']
        eqv = {p: None, d['q']: '%s_q' % nm, d['r']: '%s_r' % nm}
        def tp(k): return None if k == p else eqv[k]
        ti, tj = tp(i), tp(j)
        if ti is None: return tj
        if tj is None: return '%s.symm' % ti
        return '(%s.symm.trans %s)' % (ti, tj)
    di, dj = need_dist(nm, i), need_dist(nm, j)
    return '(%s.trans %s.symm)' % (di[1], dj[1])
def dist_le(nm, i):
    kind, t = need_dist(nm, i)
    return t if kind == 'le' else '(le_of_eq %s)' % t

# per-cell sign lemmas and cell proofs
CELLTXT = []
for i, poly in CELLS.items():
    n = len(poly)
    edges = []
    for k in range(n):
        A, B = poly[k], poly[(k + 1) % n]
        tA, tB = tight(A, i), tight(B, i)
        common = [t for t in tA if t in tB]
        assert len(common) == 1, (i, A, B, tA, tB)
        edges.append((A, B, common[0]))
    for k in range(1, n - 1):   # fan triangles
        sign_lemma('t%d_%d' % (i, k), orient_txt(poly[0], poly[k], poly[k + 1]), orient_sym(poly[0], poly[k], poly[k + 1]))
    for k, (A, B, con) in enumerate(edges):
        if isinstance(con, int):
            sign_lemma('h%d_%d' % (i, k), hd_bis_txt(A, B, i, con), hd_bis_sym(A, B, i, con))
        else:
            txt, sym = SIDE[con][1](A, B)
            sign_lemma('h%d_%d' % (i, k), txt, sym)
    for nm in poly: need_dist(nm, i)
    for (A, B, con) in edges:
        if isinstance(con, int): bis_eq(A, i, con); bis_eq(B, i, con)
    T = []
    t = T.append
    t('lemma cell%d (x : RealPoint) (hx : inUnitSquare x) (hmin : ∀ j : Fin 6, sqDist x (Fs %d) ≤ sqDist x (Fs j)) :\n'
      '    sqDist x (Fs %d) ≤ R6 ^ 2 := by' % (i, i, i))
    t('  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx')
    nb = sorted({con for (_, _, con) in edges if isinstance(con, int)})
    for j in nb: t('  have m%d : sqDist x F%d ≤ sqDist x F%d := hmin %d' % (j, i, j, j))
    for k, (A, B, con) in enumerate(edges):
        if isinstance(con, int):
            t('  have e%d : 0 ≤ orient %s %s x := edge_bis %s %s x F%d F%d %s %s h%d_%d m%d'
              % (k, A, B, A, B, i, con, bis_eq(A, i, con), bis_eq(B, i, con), i, k, con))
        else:
            ln, _, hx = SIDE[con]
            t('  have e%d : 0 ≤ orient %s %s x := %s %s %s x rfl rfl h%d_%d %s' % (k, A, B, ln, A, B, i, k, hx))
    # fan: w0 = poly[0], b = poly[1], v = poly[2], L = poly[3:]
    tup = []
    for k in range(1, n - 1):
        tup += ['t%d_%d' % (i, k), 'e%d' % k]
    tup.append('e%d' % (n - 1))
    rest = poly[2:]
    allv = 'List.forall_mem_cons.2 ⟨%s, ' % dist_le(rest[0], i)
    closing = ''
    for nm in rest[1:]:
        allv += 'List.forall_mem_cons.2 ⟨%s, ' % dist_le(nm, i)
    allv += 'fun _ h => by simp at h' + '⟩' * len(rest)
    t('  have hf : fanP %s x %s (%s :: [%s]) := by\n    simp only [fanP]\n    exact ⟨%s⟩'
      % (poly[0], poly[1], poly[2], ', '.join(poly[3:]), ', '.join(tup)))
    t('  have h := fan %s x F%d (R6 ^ 2) %s [%s] %s %s e0 hf %s\n    (%s)'
      % (poly[0], i, dist_le(poly[0], i), ', '.join(poly[3:]), poly[1], poly[2], dist_le(poly[1], i), allv))
    t('  exact h.1\n')
    CELLTXT.append('\n'.join(T))
w('/-! ## The six cells -/\n')
for T in CELLTXT: w(T)
w('''/-- **E3.**  The six closed disks of radius `R6` centered at the candidate `Fs` cover the closed unit square. -/
theorem cover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (Fs i) ≤ R6 ^ 2 := by
  intro x hx
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => sqDist x (Fs j)) Finset.univ_nonempty
  have hmin : ∀ j, sqDist x (Fs i) ≤ sqDist x (Fs j) := fun j => hi j (Finset.mem_univ j)
  refine ⟨i, ?_⟩
  fin_cases i''')
for i in range(6): w('  · exact cell%d x hx hmin' % i)
BD = 'aS_bd.1, aS_bd.2, uS_bd.1, uS_bd.2, cS_bd.1, cS_bd.2, vS_bd.1, vS_bd.2'
w('\n/-- The candidate centers lie in the closed unit square. -/')
w('theorem Fs_sq : ∀ i, inUnitSquare (Fs i) := by\n  intro i\n  fin_cases i')
for i in range(6):
    fx, fy = FT[i]
    w('  · show 0 ≤ %s ∧ %s ≤ 1 ∧ 0 ≤ %s ∧ %s ≤ 1' % (fx, fx, fy, fy))
    w('    exact ⟨by linarith [%s], by linarith [%s], by linarith [%s], by linarith [%s]⟩' % (BD, BD, BD, BD))
w('\nend P6E\n')
open(os.path.join(HERE, '..', 'parts', 'I_cover.lean'), 'w').write('\n'.join(L))
print('wrote I_cover.lean', len(L), 'lines;', nconds[0], 'interval conditions')
