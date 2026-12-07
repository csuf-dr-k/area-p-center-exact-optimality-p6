"""Generate parts/G_nf.lean: the near-field theorem NF on the product of the robust boxes P6R.msBox (own code).

Adapted (2026-12-07) from Research/ExactOptimalityP8/generators/gen_nf.py to p = 6.  For centers G with G i in
P6R.msBox i (half-width 1/2000 around the rational P6R.msCenter), the ten weighted contact points of the stress S1
are realized as: the corners (1,1) and (0,0) (owners G2, G5), six side tie points (sideY on y = 1: G0|G1, G1|G2;
on y = 0: G3|G4, G4|G5; sideX on x = 0: G0|G5; on x = 1: G2|G3) and two circumcenters (G1 G2 G4, G1 G4 G5), each in
the closed unit square and with its designated owners nearest among all six centers.  Each polynomial sign condition
is certified by the kernel interval evaluator on its exact Taylor expansion around the box center; the identity with
the geometric expression is checked by `ring`.  Simp sets contain exactly the definitions in each statement.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
# P6R.msCenter (Research/NonAttainmentP6/P6Main.lean), exact rationals; P6R.boxHalf = 1/2000
MSC = [('28329/200000', '736989/1000000'), ('459783/1000000', '151797/200000'), ('409069/500000', '763011/1000000'),
       ('171671/200000', '263011/1000000'), ('540217/1000000', '48203/200000'), ('90931/500000', '236989/1000000')]
H = sp.Rational(1, 2000)
NC = 6
CK = [sp.Rational(MSC[k // 2][k % 2]) for k in range(2 * NC)]
# contacts: kind, owners (first = base owner), data
CT = [('corner', [2], (1, 1)), ('corner', [5], (0, 0)),
      ('sideY', [0, 1], 1), ('sideY', [1, 2], 1), ('sideY', [3, 4], 0), ('sideY', [4, 5], 0),
      ('sideX', [0, 5], 0), ('sideX', [2, 3], 1),
      ('circ', [1, 2, 4], None), ('circ', [1, 4, 5], None)]
# S1 pair order (contact index in CT, center)
S1PAIRS = [(0, 2), (1, 5), (2, 0), (2, 1), (3, 1), (3, 2), (4, 3), (4, 4), (5, 4), (5, 5), (6, 0), (6, 5), (7, 3),
           (7, 2), (8, 1), (8, 2), (8, 4), (9, 1), (9, 4), (9, 5)]
X = sp.symbols('x0:%d' % (2 * NC))
P = [(X[2 * i], X[2 * i + 1]) for i in range(NC)]
SUB0 = {X[k]: CK[k] for k in range(2 * NC)}


def lq(r):
    r = sp.Rational(r)
    return '(%d : ℚ)' % r.p if r.q == 1 else '((%d : ℚ) / %d)' % (r.p, r.q)


def gname(i): return '(G %d)' % i


def geom(j):
    kind, own, dat = CT[j]
    if kind == 'sideX':
        p, q = own; (px, py), (qx, qy) = P[p], P[q]; fx = dat
        D = 2 * (qy - py); Ny = ((qx - fx) ** 2 + qy ** 2) - ((px - fx) ** 2 + py ** 2); Nx = fx * D
        dl = 'eDx %s %s' % (gname(p), gname(q)); nyl = 'eNx %s %s %d' % (gname(p), gname(q), fx)
        return D, Nx, Ny, [1], (dl, '%d * %s' % (fx, dl), nyl, 'sideX %s %s %d' % (gname(p), gname(q), fx))
    if kind == 'sideY':
        p, q = own; (px, py), (qx, qy) = P[p], P[q]; fy = dat
        D = 2 * (qx - px); Nx = ((qy - fy) ** 2 + qx ** 2) - ((py - fy) ** 2 + px ** 2); Ny = fy * D
        dl = 'eDy %s %s' % (gname(p), gname(q)); nxl = 'eNy %s %s %d' % (gname(p), gname(q), fy)
        return D, Nx, Ny, [0], (dl, nxl, '%d * %s' % (fy, dl), 'sideY %s %s %d' % (gname(p), gname(q), fy))
    p, q, r = own; (px, py), (qx, qy), (rx, ry) = P[p], P[q], P[r]
    Aq = (qx ** 2 + qy ** 2) - (px ** 2 + py ** 2); Ar = (rx ** 2 + ry ** 2) - (px ** 2 + py ** 2)
    D = 2 * ((qx - px) * (ry - py) - (qy - py) * (rx - px)); Nx = Aq * (ry - py) - Ar * (qy - py); Ny = (qx - px) * Ar - (rx - px) * Aq
    args = '%s %s %s' % (gname(p), gname(q), gname(r))
    return D, Nx, Ny, [0, 1], ('cD ' + args, 'cNx ' + args, 'cNy ' + args, 'circ ' + args)


minmargin = [None]


def centered_pe(expr):
    d = sp.symbols('d0:%d' % (2 * NC))
    e = sp.expand(expr.subs({X[k]: CK[k] + d[k] for k in range(2 * NC)}))
    Pd = sp.Poly(e, *d)
    parts = []
    for mon, co in Pd.terms():
        fac = []
        for k, ex in enumerate(mon):
            if ex == 0: continue
            dk = '(.sub (.var %d) (.cst %s))' % (k, lq(CK[k]))
            if ex == 1: fac.append(dk)
            elif ex == 2: fac.append('(.sq %s)' % dk)
            else:
                t = '(.sq %s)' % dk
                for _ in range(ex - 2): t = '(.mul %s %s)' % (t, dk)
                fac.append(t)
        if not fac: parts.append('(.cst %s)' % lq(co)); continue
        t = fac[0]
        for f in fac[1:]: t = '(.mul %s %s)' % (t, f)
        parts.append('(.mul (.cst %s) %s)' % (lq(co), t))
    while len(parts) > 1:
        nxt = [('(.add %s %s)' % (parts[i], parts[i + 1])) for i in range(0, len(parts) - 1, 2)]
        if len(parts) % 2: nxt.append(parts[-1])
        parts = nxt
    c0 = Pd.coeff_monomial(1)
    lb = c0 - sum(abs(c) * H ** sum(m) for m, c in Pd.terms() if sum(m) > 0)
    assert lb > 0, ('Taylor bound fails', expr)
    rel = lb / c0
    if minmargin[0] is None or rel < minmargin[0][0]: minmargin[0] = (float(rel), float(lb), float(c0))
    return parts[0], lb


def needed(stmt):
    """definitions occurring in the statement text (cNx/cNy unfold to cA)"""
    out = ['PE.ev', 'envG']
    for nm in ['eDx', 'eNx', 'eDy', 'eNy', 'cD', 'cNx', 'cNy', 'phiL', 'sqDist']:
        if (nm + ' ') in stmt: out.append(nm)
    if 'cNx ' in stmt or 'cNy ' in stmt: out.append('cA')
    return out


L = []
w = L.append
w('''/-!
# E4b: near-field theorem on the product of the robust boxes `P6R.msBox`

`NB` is the set of center tuples whose 12 coordinates lie in the closed boxes of half-width `1/2000` around the
rational centers `P6R.msCenter` of the completed p = 6 project (`nb_of_msBox`).  On `NB` the ten weighted contact
points of the stress `S1` are realized by the corners `(1,1)`, `(0,0)`, six side tie points of bisectors and two
circumcenters that lie in the closed unit square and whose designated owners are nearest among all six centers:
polynomial sign conditions, each certified by kernel interval evaluation of its exact Taylor expansion around the
box center.  Covering then bounds every weighted contact by `r ^ 2`, and `S1` gives `R6 ^ 2 ≤ r ^ 2`, hence
`R6 ≤ r` (theorem `NF`).  The lower bound holds for ARBITRARY center tuples in the boxes (no symmetry assumed).
Generated by `generators/gen_nf.py` (adapted from the P8 project).
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)
''')
w('/-- Coordinates of a center tuple as an environment for the interval evaluator. -/')
w('noncomputable def envG (G : Fin 6 → RealPoint) : ℕ → ℝ := fun n =>\n  [%s].getD n 0' % ', '.join(
    '(G %d).%d' % (k // 2, k % 2 + 1) for k in range(2 * NC)))
w('/-- The product of the boxes `P6R.msBox i` as a rational interval list (coordinates `2i`, `2i+1`). -/')
w('def BBN : List (ℚ × ℚ) := [%s]' % ', '.join('(%s, %s)' % (lq(CK[k] - H), lq(CK[k] + H)) for k in range(2 * NC)))
w('/-- Center tuples in the near-field box. -/')
w('def NB : Set (Fin 6 → RealPoint) := {G | InB BBN (envG G)}')
w('''
/-- Every center tuple with `G i ∈ P6R.msBox i` for all `i` lies in `NB`. -/
lemma nb_of_msBox (G : Fin 6 → RealPoint) (hG : ∀ i, P6R.inRect (P6R.msBox i) (G i)) : G ∈ NB := by''')
for i in range(NC):
    w('  have h%d := hG %d' % (i, i))
hs = ' '.join('h%d' % i for i in range(NC))
w('  simp only [P6R.inRect, P6R.msBox, P6R.msCenter, P6R.boxHalf] at %s' % hs)
w('  norm_num at %s' % hs)
w('  intro n')
w('  match n with')
for k in range(2 * NC):
    i, c = k // 2, k % 2
    acc = ('h%d.1' % i, 'h%d.2.1' % i) if c == 0 else ('h%d.2.2.1' % i, 'h%d.2.2.2' % i)
    lem = 'List.getD_cons_zero' if k == 0 else 'List.getD_cons_succ, List.getD_cons_zero'
    w('  | %d => simp only [BBN, envG, %s]; norm_num; exact ⟨by linarith [%s], by linarith [%s]⟩' % (k, lem, acc[0], acc[1]))
w('  | n + %d => simp [BBN, envG]' % (2 * NC))
w('lemma gpos (e : PE) (r : ℝ) (G : Fin 6 → RealPoint) (hG : G ∈ NB) (hr : e.ev (envG G) = r)\n'
  '    (hc : e.posB BBN = true) : 0 < r :=\n  hr ▸ PE.posB_sound BBN _ hG e hc\n')

nconds = [0]


def cond_lemma(name, stmt, expr):
    pe, lb = centered_pe(expr)
    w('lemma %s (G : Fin 6 → RealPoint) (hG : G ∈ NB) : %s :=\n  gpos %s _ G hG (by simp [%s]; ring) (by decide +kernel)'
      % (name, stmt, pe, ', '.join(needed(stmt))))
    nconds[0] += 1


vert_info = {}
for j, (kind, own, dat) in enumerate(CT):
    if kind == 'corner':
        o = own[0]; (cx, cy) = dat
        for l in range(NC):
            if l == o: continue
            ex = ((cx - P[l][0]) ** 2 + (cy - P[l][1]) ** 2) - ((cx - P[o][0]) ** 2 + (cy - P[o][1]) ** 2)
            cond_lemma('nK%d_%d' % (j, l), '0 < sqDist (%d, %d) (G %d) - sqDist (%d, %d) (G %d)' % (cx, cy, l, cx, cy, o), ex)
        continue
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    s = 1 if D.subs(SUB0) > 0 else -1
    vert_info[j] = (s, comps)
    neg = (lambda t: t) if s == 1 else (lambda t: '-(%s)' % t)
    cond_lemma('nD%d' % j, '0 < %s' % neg(dl), s * D)
    for c in comps:
        Nc, ncl = (Nx, nxl) if c == 0 else (Ny, nyl)
        cond_lemma('nQ%d_%d_0' % (j, c), '0 < %s' % neg(ncl), s * Nc)
        cond_lemma('nQ%d_%d_1' % (j, c), '0 < %s' % neg('%s - %s' % (dl, ncl)), s * (D - Nc))
    o = own[0]
    for l in range(NC):
        if l in own: continue
        phi = D * ((P[l][0] ** 2 + P[l][1] ** 2) - (P[o][0] ** 2 + P[o][1] ** 2)) - 2 * (Nx * (P[l][0] - P[o][0]) + Ny * (P[l][1] - P[o][1]))
        cond_lemma('nL%d_%d' % (j, l), '0 < %s' % neg('phiL (%s) (%s) (%s) (G %d) (G %d)' % (dl, nxl, nyl, o, l)), s * phi)

COVH = '(hc : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2)'
WLT = {}
for j, (kind, own, dat) in enumerate(CT):
    o = own[0]
    if kind == 'corner':
        (cx, cy) = dat
        wl = '(%d, %d)' % (cx, cy)
        WLT[j] = wl
        w('lemma nv%d (G : Fin 6 → RealPoint) (hG : G ∈ NB) (r : ℝ)\n    %s :\n    sqDist %s (G %d) ≤ r ^ 2 := by'
          % (j, COVH, wl, o))
        w('  have hmin : ∀ k, sqDist %s (G %d) ≤ sqDist %s (G k) := by' % (wl, o, wl))
        w('    intro k; fin_cases k')
        for k in range(NC):
            if k == o: w('    · exact le_refl _')
            else: w('    · exact le_of_lt (sub_pos.1 (nK%d_%d G hG))' % (j, k))
        w('  exact owner_le hc _ ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ %d hmin' % o)
        continue
    D, Nx, Ny, comps, (dl, nxl, nyl, wl) = geom(j)
    WLT[j] = wl
    concl = ' ∧ '.join('sqDist (%s) (G %d) ≤ r ^ 2' % (wl, i) for i in own)
    w('lemma nv%d (G : Fin 6 → RealPoint) (hG : G ∈ NB) (r : ℝ)\n    %s :\n    %s := by' % (j, COVH, concl))
    s, comps = vert_info[j]
    w('  have hD := nD%d G hG' % j)
    w('  have hD0 : %s ≠ 0 := by intro h0; rw [h0] at hD; norm_num at hD' % dl)
    PRIME = '' if s == 1 else "'"
    if kind == 'circ':
        args = '(G %d) (G %d) (G %d)' % tuple(own)
        w('  have h1 := circ_1 %s hD0' % args)
        w('  have h2 := circ_2 %s hD0' % args)
        w('  have eq_q := circ_eq_q %s (orient_ne %s hD0)' % (args, args))
        w('  have eq_r := circ_eq_r %s (orient_ne %s hD0)' % (args, args))
        w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
        w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
        w('  have hQ : inUnitSquare (%s) := ⟨a.1, a.2, b.1, b.2⟩' % wl)
        eqs = {own[1]: 'eq_q', own[2]: 'eq_r'}
    else:
        p, q = own
        if kind == 'sideX':
            fx = dat
            w('  have h2 := sideX_2 (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have h1 : (%s).1 * %s = %d * %s := rfl' % (wl, dl, fx, dl))
            w('  have eq_q := sideX_eq (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, j, j))
            w('  have hQ : inUnitSquare (%s) := ⟨by simp [sideX], by simp [sideX], b.1, b.2⟩' % wl)
        else:
            fy = dat
            w('  have h1 := sideY_1 (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have h2 : (%s).2 * %s = %d * %s := rfl' % (wl, dl, fy, dl))
            w('  have eq_q := sideY_eq (G %d) (G %d) %d hD0' % (p, q, fy))
            w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, j, j))
            w('  have hQ : inUnitSquare (%s) := ⟨a.1, a.2, by simp [sideY], by simp [sideY]⟩' % wl)
        eqs = {q: 'eq_q'}
    w('  have hmin : ∀ k, sqDist (%s) (G %d) ≤ sqDist (%s) (G k) := by' % (wl, o, wl))
    w('    intro k; fin_cases k')
    for k in range(NC):
        if k == o: w('    · exact le_refl _')
        elif k in own: w('    · exact le_of_eq %s' % eqs[k])
        else: w('    · exact le_of_phi%s _ _ _ _ _ _ h1 h2 hD (nL%d_%d G hG)' % (PRIME, j, k))
    w('  have h3 := owner_le hc _ hQ %d hmin' % o)
    parts = ['h3'] + ['(by rw [← %s]; exact h3)' % eqs[i] for i in own[1:]]
    w('  exact ⟨%s⟩' % ', '.join(parts))

# NF theorem
w('''
/-- **Near-field theorem (E4).**  Every covering of the closed unit square by six disks of radius `r ≥ 0` whose
centers lie in the robust boxes `P6R.msBox` (center `i` in box `i`; arbitrary otherwise, no symmetry assumed) has
`R6 ≤ r`. -/
theorem NF (G : Fin 6 → RealPoint) (hG : ∀ i, P6R.inRect (P6R.msBox i) (G i)) (r : ℝ) (hr : 0 ≤ r)
    %s : R6 ≤ r := by
  have hN := nb_of_msBox G hG''' % COVH)
for j in range(len(CT)): w('  have v%d := nv%d G hN r hc' % (j, j))
# witnesses x1 x2 x5 x6 y8 y9 s11 s10
wit = ['(%s).1' % WLT[2], '(%s).1' % WLT[3], '(%s).1' % WLT[4], '(%s).1' % WLT[5], '(%s).2' % WLT[6], '(%s).2' % WLT[7],
       WLT[8], WLT[9]]
accs = []
for (j, i) in S1PAIRS:
    own = CT[j][1]
    n = len(own); k = own.index(i)
    accs.append('v%d' % j + ('.2' * k) + ('.1' if k < n - 1 else ''))
w('  have h := S1 G %s\n    (r ^ 2) %s' % (' '.join('(%s)' % t for t in wit), ' '.join(accs)))
w('  nlinarith [R6_pos]')
w('\nend P6E\n')
open(os.path.join(HERE, '..', 'parts', 'G_nf.lean'), 'w').write('\n'.join(L))
print('wrote G_nf.lean', len(L), 'lines;', nconds[0], 'conditions; min relative Taylor margin', minmargin[0])
