#!/usr/bin/env python3
"""Generate parts/J_bridge.lean: the polynomial bridge mS (R6 ^ 2) = 0 (own code, untrusted until Lean).

Adapted from Research/ExactOptimalityP8/generators/gen_bridge.py (own code of the p = 8 project).
Difference: the system involves R only through R ^ 2, so the shape lemma is parametrized by s = R ^ 2
(degree-26 field), and the shape point is (pA s / DN, pU s / DN, pC s / DN, pV s / DN, sqrt s).

Data: bridge/shape.pkl from bridge/shape.py (exact elimination over Q; shape identities verified there).
Lean re-checks every identity by `ring`, the root enclosure by kernel interval evaluation (`PE.posB`,
`decide +kernel`), the sign change of mS by `norm_num`, and monotonicity of mS by a kernel interval check.
usage: gen_bridge.py bridge/shape.pkl OUT.lean
"""
import sys, pickle
from fractions import Fraction as Fr
from math import lcm
import sympy as sp
from sympy import QQ
import mpmath as mp
sys.path.insert(0, '.')
from sysdef import gpoly, MID

EPS = Fr(1, 10**40)
MQ = [Fr(int(m.p), int(m.q)) for m in MID]
L0, H0 = Fr(2987270622369191, 10**16), Fr(2987270622369192, 10**16)   # R6_bd (parts/D_root.lean); the bridge
# statement spells them exactly as R6_bd does, `(2987270622369191 / 10 ^ 16 : ℝ)`

def rq(q):
    q = Fr(q)
    if q.denominator == 1: return f'({q.numerator} : ℚ)'
    return f'(({q.numerator} : ℚ) / {q.denominator})'
def rr(q):
    q = Fr(q)
    if q.denominator == 1: return f'({q.numerator} : ℝ)'
    return f'(({q.numerator} : ℝ) / {q.denominator})'
def poly(cs, v='s'):
    terms = []
    for k, c in enumerate(cs):
        if c == 0: continue
        terms.append(f'({c} : ℝ)' if k == 0 else (f'({c} : ℝ) * {v}' if k == 1 else f'({c} : ℝ) * {v} ^ {k}'))
    return ' + '.join(terms)
def horner_pe(cs, var):
    h = f'(.cst {rq(cs[-1])})'
    for c in reversed(cs[:-1]):
        h = f'(.add (.mul {h} (.var {var})) (.cst {rq(c)}))'
    return h
def imul(p, q):
    pr = [p[0]*q[0], p[0]*q[1], p[1]*q[0], p[1]*q[1]]; return (min(pr), max(pr))
def horner_iv(cs, I):
    h = (Fr(cs[-1]), Fr(cs[-1]))
    for c in reversed(cs[:-1]):
        m = imul(h, I); h = (m[0]+c, m[1]+c)
    return h
def tofr(x):
    x = sp.Rational(str(x)) if not isinstance(x, sp.Rational) else x
    return Fr(int(x.p), int(x.q))

def main():
    d = pickle.load(open(sys.argv[1], 'rb'))
    CO = [int(x) for x in d['mS']]
    rows = [[tofr(x) for x in d[k]] for k in ('a', 'u', 'c', 'v')]
    Dn = 1
    for row in rows:
        for q in row: Dn = lcm(Dn, q.denominator)
    ints = [[int(q * Dn) for q in row] for row in rows]
    print('degree', len(CO) - 1, 'common denominator digits', len(str(Dn)), 'max numerator digits',
          max(len(str(abs(x))) for row in ints for x in row))
    s = sp.symbols('s')
    M = sp.Poly(list(reversed(CO)), s, domain=QQ)
    A, U, C, V = [sp.Poly(list(reversed(row)), s, domain=QQ) for row in ints]
    S_ = sp.Poly(s, s, domain=QQ); DD = sp.Poly(Dn, s, domain=QQ)
    a_, u_, c_, v_ = sp.symbols('a u c v')
    G = sp.Poly(gpoly(a_, u_, c_, v_), a_, u_, c_, v_)
    gnum = sp.Poly(0, s, domain=QQ); gstr = []
    for (i, j, k, l), cf in G.terms():
        dg = i + j + k + l
        gnum += int(cf) * A**i * U**j * C**k * V**l * DD**(4 - dg)
        fac = [f'({int(cf)} : ℝ)']
        for nm, e in (('pA s', i), ('pU s', j), ('pC s', k), ('pV s', l), ('D', 4 - dg)):
            if e == 1: fac.append(nm)
            elif e > 1: fac.append(f'{nm} ^ {e}')
        gstr.append(' * '.join(fac))
    nums = [A**2 + (DD - U)**2 - DD**2*S_,
            (2*A - 2*C + DD)**2 + (2*DD - 2*V)**2 - 4*DD**2*S_,
            4*(DD - C)**2 + (2*U - DD)**2 - 4*DD**2*S_,
            4*(DD - 2*A - C)**2 + (DD + 2*U - 4*V)**2 - 4*DD**2*S_,
            gnum]
    quots = []
    for v in nums:
        q, rem = v.div(M)
        assert rem.is_zero
        qc = [tofr(c) for c in reversed(q.all_coeffs())]
        den = 1
        for c in qc: den = lcm(den, c.denominator)
        quots.append((den, [int(c * den) for c in qc]))
        print('identity: num deg', v.degree(), 'quot deg', q.degree(), 'quot den digits', len(str(den)))
    # root interval of width 1e-60 in s
    P = lambda x: sum(c*x**k for k, c in enumerate(CO))
    mp.mp.dps = 200
    rho = mp.findroot(P, mp.mpf(float(MQ[4])**2))
    n = int(mp.floor(rho * mp.mpf(10)**60))
    lo, hi = Fr(n, 10**60), Fr(n + 1, 10**60)
    slo, shi = (P(lo) > 0), (P(hi) > 0)
    assert slo != shi
    sgn_lo_pos = slo
    assert (MQ[4] - EPS)**2 <= lo and hi <= (MQ[4] + EPS)**2 and MQ[4] - EPS > 0
    I = (lo, hi)
    K = []
    for i, cs in enumerate(ints):
        v = horner_iv(cs, I)
        Klo, Khi = Dn*(MQ[i]-EPS), Dn*(MQ[i]+EPS)
        assert v[0] - Klo > 0 and Khi - v[1] > 0, i
        print('coord', i, 'relative margin', float(min(v[0]-Klo, Khi-v[1]) / (Dn*EPS)))
        K.append((Klo, Khi))
    J = (L0**2, H0**2); nn = len(CO) - 1
    q = horner_iv(CO[nn:], J)
    for k in range(nn-2, -1, -1):
        m = imul(q, J); bk = horner_iv(CO[k+1:], J); q = (m[0]+bk[0], m[1]+bk[1])
    print('DQ interval on J', float(q[0]), float(q[1]))
    assert q[1] < 0 or q[0] > 0
    dq_neg = q[1] < 0
    D = f'({Dn} : ℝ)'
    o = []
    o.append('''/-!
# Polynomial bridge: `R6 ^ 2` is a root of an explicit degree-26 integer polynomial `mS`

`mS` was found by exact elimination over ℚ (`generators/bridge/shape.py`, sympy; advisory: `mS` is
irreducible over ℚ, so it is the minimal polynomial of `R6 ^ 2`, and `m52 r = mS (r ^ 2)` (degree 52) is
irreducible too, hence the minimal polynomial of `R6`).  Lean proves only the root and uniqueness claims
below, not irreducibility.

Proof.  The system involves `R` only through `R ^ 2`.  `pA pU pC pV` are integer polynomials of degree 25
such that, with `D` their common denominator (a 338-digit integer, written inline), `(pA s / D, pU s / D, pC s / D, pV s / D, √s)` solves `sys`
whenever `mS s = 0` and `0 ≤ s` (identities `id1 … idg`, each `numerator = quotient * mS s`, checked by
`ring`).  A real root `ρ` of `mS` lies in an interval of width `10⁻⁶⁰` (sign change by `norm_num`,
intermediate value theorem); kernel interval evaluation (`PE.posB`, `decide +kernel`) puts the shape point at
`ρ` inside the frozen box `Bx`.  Uniqueness of the root in `Bx` (`C0`) gives `xs = xr ρ`, hence
`R6 = √ρ`, `R6 ^ 2 = ρ` and `mS (R6 ^ 2) = 0`.  Finally `mS r - mS s = (r - s) * DQ r s` with `DQ` of
constant sign on `[L0 ^ 2, H0 ^ 2]` (kernel interval check), where `[L0, H0]` is the enclosure `R6_bd`; so
`R6 ^ 2` is the only root of `mS` there and `R6` the only root of `m52` in `[L0, H0]`.

Generated by `generators/gen_bridge.py` (own code, adapted from the p = 8 bridge generator).
-/

namespace P6E
''')
    o.append('/-- The degree-26 integer polynomial of `R6 ^ 2` (ascending powers). -/')
    o.append('noncomputable def mS (s : ℝ) : ℝ :=\n  ' + poly(CO))
    o.append('')
    o.append('/-- The degree-52 polynomial of `R6`: `m52 r = mS (r ^ 2)`. -/')
    o.append('noncomputable def m52 (r : ℝ) : ℝ := mS (r ^ 2)')
    o.append('')
    for nm, row in zip(['pA', 'pU', 'pC', 'pV'], ints):
        o.append(f'/-- Shape numerator (integer coefficients, ascending powers). -/')
        o.append(f'noncomputable def {nm} (s : ℝ) : ℝ :=\n  ' + poly(row))
        o.append('')
    lhs = [f'pA s ^ 2 + ({D} - pU s) ^ 2 - {D} ^ 2 * s',
           f'(2 * pA s - 2 * pC s + {D}) ^ 2 + (2 * {D} - 2 * pV s) ^ 2 - 4 * {D} ^ 2 * s',
           f'4 * ({D} - pC s) ^ 2 + (2 * pU s - {D}) ^ 2 - 4 * {D} ^ 2 * s',
           f'4 * ({D} - 2 * pA s - pC s) ^ 2 + ({D} + 2 * pU s - 4 * pV s) ^ 2 - 4 * {D} ^ 2 * s',
           ' +\n      '.join(g.replace('* D', '* ' + D) for g in gstr)]
    used = [['pA', 'pU'], ['pA', 'pC', 'pV'], ['pU', 'pC'], ['pA', 'pU', 'pC', 'pV'], ['pA', 'pU', 'pC', 'pV']]
    names = ['id1', 'id2', 'id3', 'id4', 'idg']
    for nm, l, u, (den, qc) in zip(names, lhs, used, quots):
        pre = '' if den == 1 else f'({den} : ℝ) * '
        o.append(f'lemma {nm} (s : ℝ) :\n    {pre}({l}) =\n      ({poly(qc)}) * mS s := by')
        o.append(f'  unfold mS {" ".join(u)}')
        o.append('  ring')
        o.append('')
    dens = [q[0] for q in quots]
    def sc(i, base):
        return f'(1 / ({dens[i]} * {base}))' if dens[i] != 1 else f'(1 / ({base}))'
    o.append(f'''/-- The shape point. -/
noncomputable def xr (s : ℝ) : Fin 5 → ℝ := ![pA s / {D}, pU s / {D}, pC s / {D}, pV s / {D}, Real.sqrt s]

lemma sys_xr (s : ℝ) (h0 : 0 ≤ s) (h : mS s = 0) : sys (xr s) = 0 := by
  have hr : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0
  have e1 := id1 s
  have e2 := id2 s
  have e3 := id3 s
  have e4 := id4 s
  have eg := idg s
  rw [h, mul_zero] at e1 e2 e3 e4 eg
  have h0' : f1 (pA s / {D}) (pU s / {D}) (pC s / {D}) (pV s / {D}) (Real.sqrt s) = 0 := by
    unfold f1
    linear_combination {sc(0, D + ' ^ 2')} * e1 - hr
  have h1 : f2 (pA s / {D}) (pU s / {D}) (pC s / {D}) (pV s / {D}) (Real.sqrt s) = 0 := by
    unfold f2
    linear_combination {sc(1, '4 * ' + D + ' ^ 2')} * e2 - hr
  have h2 : f3 (pA s / {D}) (pU s / {D}) (pC s / {D}) (pV s / {D}) (Real.sqrt s) = 0 := by
    unfold f3
    linear_combination {sc(2, '4 * ' + D + ' ^ 2')} * e3 - hr
  have h3 : f4 (pA s / {D}) (pU s / {D}) (pC s / {D}) (pV s / {D}) (Real.sqrt s) = 0 := by
    unfold f4
    linear_combination {sc(3, '4 * ' + D + ' ^ 2')} * e4 - hr
  have h4 : g0 (pA s / {D}) (pU s / {D}) (pC s / {D}) (pV s / {D}) (Real.sqrt s) = 0 := by
    unfold g0
    linear_combination {sc(4, D + ' ^ 4')} * eg
  funext i
  fin_cases i
  · exact h0'
  · exact h1
  · exact h2
  · exact h3
  · exact h4
''')
    LO, HI = rr(lo), rr(hi)
    first, second = ('0 < mS', 'mS') if sgn_lo_pos else ('mS', '0 < mS')
    lo_stmt = f'0 < mS {LO}' if sgn_lo_pos else f'mS {LO} < 0'
    hi_stmt = f'mS {HI} < 0' if sgn_lo_pos else f'0 < mS {HI}'
    ivt = 'intermediate_value_Icc\'' if sgn_lo_pos else 'intermediate_value_Icc'
    pair = '⟨mS_hi.le, mS_lo.le⟩' if sgn_lo_pos else '⟨mS_lo.le, mS_hi.le⟩'
    o.append(f'''/-! ### A real root of `mS` in an interval of width `10⁻⁶⁰` -/

lemma mS_lo : {lo_stmt} := by
  unfold mS
  norm_num

lemma mS_hi : {hi_stmt} := by
  unfold mS
  norm_num

lemma mS_cont : Continuous mS := by
  unfold mS
  fun_prop

lemma root_ex : ∃ ρ : ℝ, {LO} ≤ ρ ∧ ρ ≤ {HI} ∧ mS ρ = 0 := by
  have hsub := {ivt} (show {LO} ≤ {HI} by norm_num) mS_cont.continuousOn
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := hsub {pair}
  exact ⟨ρ, h1, h2, h3⟩

/-! ### The shape point at the root lies in the frozen box -/

/-- One-variable environment. -/
noncomputable def envR (ρ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | _ => 0

/-- The root interval as a one-variable box. -/
def BR : List (ℚ × ℚ) := [({rq(lo)}, {rq(hi)})]

lemma inBR (ρ : ℝ) (h1 : {LO} ≤ ρ) (h2 : ρ ≤ {HI}) : InB BR (envR ρ) := by
  intro i
  match i with
  | 0 =>
    show (((BR.getD 0 (0, 0)).1 : ℚ) : ℝ) ≤ ρ ∧ ρ ≤ (((BR.getD 0 (0, 0)).2 : ℚ) : ℝ)
    simp only [BR, List.getD_cons_zero]
    push_cast
    exact ⟨h1, h2⟩
  | n + 1 =>
    show (((BR.getD (n + 1) (0, 0)).1 : ℚ) : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (((BR.getD (n + 1) (0, 0)).2 : ℚ) : ℝ)
    simp [BR]

lemma bpos (e : PE) (ρ t : ℝ) (hB : InB BR (envR ρ)) (ht : e.ev (envR ρ) = t)
    (hc : e.posB BR = true) : 0 < t :=
  ht ▸ PE.posB_sound BR _ hB e hc
''')
    pn = ['pA', 'pU', 'pC', 'pV']
    for i, cs in enumerate(ints):
        Klo, Khi = K[i]
        h = horner_pe(cs, 0)
        o.append(f'lemma s{i}lo (ρ : ℝ) (hB : InB BR (envR ρ)) : 0 < {pn[i]} ρ - {rr(Klo)} :=')
        o.append(f'  bpos (.sub {h} (.cst {rq(Klo)})) ρ _ hB\n    (by simp only [PE.ev, envR, {pn[i]}]; push_cast; ring) (by decide +kernel)')
        o.append('')
        o.append(f'lemma s{i}hi (ρ : ℝ) (hB : InB BR (envR ρ)) : 0 < {rr(Khi)} - {pn[i]} ρ :=')
        o.append(f'  bpos (.sub (.cst {rq(Khi)}) {h}) ρ _ hB\n    (by simp only [PE.ev, envR, {pn[i]}]; push_cast; ring) (by decide +kernel)')
        o.append('')
    blk = []
    for i in range(4):
        blk.append(f'''  · show (mQ {i} : ℝ) - 1 / 10 ^ 40 ≤ {pn[i]} ρ / {D} ∧ {pn[i]} ρ / {D} ≤ (mQ {i} : ℝ) + 1 / 10 ^ 40
    norm_num [mQ]
    constructor <;> linarith''')
    o.append(f'''lemma xr_mem (ρ : ℝ) (h1 : {LO} ≤ ρ) (h2 : ρ ≤ {HI}) : xr ρ ∈ Bx := by
  have hB := inBR ρ h1 h2
  have a0 := s0lo ρ hB
  have b0 := s0hi ρ hB
  have a1 := s1lo ρ hB
  have b1 := s1hi ρ hB
  have a2 := s2lo ρ hB
  have b2 := s2hi ρ hB
  have a3 := s3lo ρ hB
  have b3 := s3hi ρ hB
  have hρ : 0 ≤ ρ := le_trans (by norm_num) h1
  refine (mem_Bx_iff _).2 fun i => ?_
  fin_cases i
''' + '\n'.join(blk) + f'''
  · show (mQ 4 : ℝ) - 1 / 10 ^ 40 ≤ Real.sqrt ρ ∧ Real.sqrt ρ ≤ (mQ 4 : ℝ) + 1 / 10 ^ 40
    constructor
    · rw [Real.le_sqrt (by norm_num [mQ]) hρ]
      have : ((mQ 4 : ℝ) - 1 / 10 ^ 40) ^ 2 ≤ {LO} := by norm_num [mQ]
      linarith
    · rw [Real.sqrt_le_left (by norm_num [mQ])]
      have : {HI} ≤ ((mQ 4 : ℝ) + 1 / 10 ^ 40) ^ 2 := by norm_num [mQ]
      linarith

/-- **Bridge, part 1.**  `R6 ^ 2` is a root of `mS`. -/
theorem S6_root : mS (R6 ^ 2) = 0 := by
  obtain ⟨ρ, h1, h2, h3⟩ := root_ex
  have hρ : 0 ≤ ρ := le_trans (by norm_num) h1
  have hx : xs = xr ρ := C0.unique xs_spec ⟨xr_mem ρ h1 h2, sys_xr ρ hρ h3⟩
  have hR : R6 = Real.sqrt ρ := by
    show xs 4 = Real.sqrt ρ
    rw [hx]
    rfl
  rw [hR, Real.sq_sqrt hρ]
  exact h3
''')
    q = horner_pe(CO[nn:], 0)
    for k in range(nn-2, -1, -1):
        q = f'(.add (.mul {q} (.var 1)) {horner_pe(CO[k+1:], 0)})'
    JL, JH = rr(L0**2), rr(H0**2)
    sgnpe = '(.neg DQpe)' if dq_neg else 'DQpe'
    o.append(f'''/-! ### Uniqueness: `R6 ^ 2` is the only root of `mS` on `[L0 ^ 2, H0 ^ 2]` -/

/-- Divided difference of `mS` (synthetic division; variable 0 = `r`, variable 1 = `s`). -/
def DQpe : PE := {q}

/-- Two-variable environment. -/
noncomputable def envL (r s : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => s
  | _ => 0

/-- The interval `[L0 ^ 2, H0 ^ 2]`, twice. -/
def BL : List (ℚ × ℚ) := [({rq(L0**2)}, {rq(H0**2)}), ({rq(L0**2)}, {rq(H0**2)})]

lemma mS_sub (r s : ℝ) : mS r - mS s = (r - s) * DQpe.ev (envL r s) := by
  simp only [DQpe, PE.ev, envL]
  push_cast
  unfold mS
  ring

lemma inBL (r s : ℝ) (hr1 : {JL} ≤ r) (hr2 : r ≤ {JH}) (hs1 : {JL} ≤ s)
    (hs2 : s ≤ {JH}) : InB BL (envL r s) := by
  intro i
  match i with
  | 0 =>
    show (((BL.getD 0 (0, 0)).1 : ℚ) : ℝ) ≤ r ∧ r ≤ (((BL.getD 0 (0, 0)).2 : ℚ) : ℝ)
    simp only [BL, List.getD_cons_zero]
    push_cast
    exact ⟨hr1, hr2⟩
  | 1 =>
    show (((BL.getD 1 (0, 0)).1 : ℚ) : ℝ) ≤ s ∧ s ≤ (((BL.getD 1 (0, 0)).2 : ℚ) : ℝ)
    simp only [BL, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    exact ⟨hs1, hs2⟩
  | n + 2 =>
    show (((BL.getD (n + 2) (0, 0)).1 : ℚ) : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (((BL.getD (n + 2) (0, 0)).2 : ℚ) : ℝ)
    simp [BL]

lemma DQ_ne (r s : ℝ) (hr1 : {JL} ≤ r) (hr2 : r ≤ {JH}) (hs1 : {JL} ≤ s)
    (hs2 : s ≤ {JH}) : DQpe.ev (envL r s) ≠ 0 := by
  have h := PE.posB_sound BL (envL r s) (inBL r s hr1 hr2 hs1 hs2) {sgnpe} (by decide +kernel)
  simp only [PE.ev] at h
  intro h'
  linarith

/-- **Bridge.**  `R6 ^ 2` is a root of the degree-26 integer polynomial `mS` and its only root in
`[L0 ^ 2, H0 ^ 2]`; equivalently `R6` is a root of the degree-52 polynomial `m52 r = mS (r ^ 2)` and its
only root in the enclosure `[L0, H0]` of `R6_bd`. -/
theorem bridge : mS (R6 ^ 2) = 0 ∧ m52 R6 = 0 ∧
    (∀ s : ℝ, {JL} ≤ s → s ≤ {JH} → mS s = 0 → s = R6 ^ 2) ∧
    ∀ r : ℝ, (2987270622369191 / 10 ^ 16 : ℝ) ≤ r → r ≤ (2987270622369192 / 10 ^ 16 : ℝ) → m52 r = 0 →
      r = R6 := by
  have hb := R6_bd
  have hl : {JL} ≤ R6 ^ 2 := by nlinarith [hb.1, hb.2]
  have hh : R6 ^ 2 ≤ {JH} := by nlinarith [hb.1, hb.2]
  have uS : ∀ s : ℝ, {JL} ≤ s → s ≤ {JH} → mS s = 0 → s = R6 ^ 2 := by
    intro s h1 h2 h3
    have e := mS_sub s (R6 ^ 2)
    rw [h3, S6_root, sub_zero] at e
    rcases mul_eq_zero.1 e.symm with h | h
    · linarith
    · exact absurd h (DQ_ne s (R6 ^ 2) h1 h2 hl hh)
  refine ⟨S6_root, S6_root, uS, fun r h1 h2 h3 => ?_⟩
  have hr2 := uS (r ^ 2) (by nlinarith) (by nlinarith) h3
  exact (sq_eq_sq₀ (by linarith) R6_pos.le).1 hr2

end P6E
''')
    open(sys.argv[2], 'w').write('\n'.join(o))
    print('wrote', sys.argv[2], sum(len(x) for x in o), 'chars')

if __name__ == '__main__':
    main()
