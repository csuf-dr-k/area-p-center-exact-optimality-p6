# Exploration (own code, untrusted until Lean): exact elimination and shape lemma for the p = 6 root system.
# Parameter s = R^2.  Output: mS (degree-26 integer polynomial), and a(s), u(s), c(s), v(s) in Q[s]/(mS).
import sys, time, pickle
sys.path.insert(0, '..')
import sympy as sp
from sympy import QQ, ZZ
from sysdef import system, MID
a, u, c, v, S, s = sp.symbols('a u c v S s')
R = sp.Symbol('R')
t0 = time.time()
E = [sp.expand(e.subs(R**2, S)) for e in system([a, u, c, v, R])]
f1, f2, f3, f4, g = E
assert not any(e.has(R) for e in E)
# 1. eliminate u (f3 - f1 is linear in u) and v (4(f2-f1) - (f4-f1) is linear in v after u)
us = sp.solve(sp.expand(f3 - f1), u); assert len(us) == 1; us = us[0]
h2u = sp.expand((f2 - f1).subs(u, us)); h4u = sp.expand((f4 - f1).subs(u, us)); gu = sp.expand(g.subs(u, us))
vsol = sp.solve(sp.expand(4*h2u - h4u), v); assert len(vsol) == 1; vs = sp.together(vsol[0])
n1 = sp.fraction(sp.factor(sp.together(h2u.subs(v, vs))))[0]
n2 = sp.fraction(sp.factor(sp.together(gu.subs(v, vs))))[0]
# 2. resultant in c -> p26(a)
res = sp.factor_list(sp.expand(sp.resultant(n1, n2, c)))
p26 = [f for f, m in res[1] if sp.degree(f, a) == 26]; assert len(p26) == 1; p26 = sp.Poly(p26[0], a, domain=QQ)
print('p26 found', round(time.time()-t0, 1))
# 3. c as a rational function of a mod p26: first subresultant of n1, n2 in c
sr = sp.subresultants(sp.Poly(n1, c), sp.Poly(n2, c))
lin = [q for q in sr if q.degree() == 1]
assert lin, 'no linear subresultant'
L = lin[-1]
c1, c0 = [sp.Poly(sp.expand(x), a, domain=QQ) for x in L.all_coeffs()]
def inv_mod(p, m):
    s_, t_, h = sp.gcdex(p, m)  # s*p + t*m = h
    assert h.degree() == 0
    return (s_ * (1 / h.LC())).rem(m) if False else (s_.quo_ground(h.LC())).rem(m)
c_a = ((-c0) * inv_mod(c1.rem(p26), p26)).rem(p26)
# check n1, n2 vanish mod p26 at (a, c_a)
def comp(expr, vals, m):
    P = sp.Poly(expr, a, c, domain=QQ)
    tot = sp.Poly(0, a, domain=QQ)
    for (i, j), cf in P.terms():
        term = sp.Poly(cf, a, domain=QQ) * sp.Poly(a, a, domain=QQ)**i
        term = term.rem(m)
        term = (term * pow_mod(vals, j, m)).rem(m)
        tot = (tot + term).rem(m)
    return tot
_pc = {}
def pow_mod(x, k, m):
    key = k
    if key not in _pc:
        r_ = sp.Poly(1, a, domain=QQ)
        for _ in range(k): r_ = (r_ * x).rem(m)
        _pc[key] = r_
    return _pc[key]
assert comp(n1, c_a, p26).is_zero and comp(n2, c_a, p26).is_zero
print('c(a) found', round(time.time()-t0, 1))
# 4. sigma(a) = S = a^2 + (1-u)^2 mod p26
sig = comp(sp.expand(a**2 + (1 - us)**2), c_a, p26)
# 5. minimal polynomial of S and a(s), c(s): linear algebra in the basis a^j
N = 26
pw = [sp.Poly(1, a, domain=QQ)]
for k in range(1, N + 1): pw.append((pw[-1] * sig).rem(p26))
def vec(P):
    co = P.all_coeffs()[::-1]
    return [QQ(x) if not isinstance(x, sp.Rational) else QQ(x.p, x.q) for x in co] + [QQ(0)] * (N - len(co))
from sympy.polys.matrices import DomainMatrix
Mt = DomainMatrix([vec(pw[k]) for k in range(N)], (N, N), QQ).transpose()   # columns = sigma^k
def solve(target):
    b = DomainMatrix([[x] for x in vec(target)], (N, 1), QQ)
    return Mt.lu_solve(b).to_Matrix()
# minimal polynomial: sigma^N = sum q_k sigma^k
qN = solve(pw[N])
mS_q = [-qN[k] for k in range(N)] + [1]
den = sp.ilcm(*[sp.Rational(x).q for x in mS_q]); mS_int = [int(sp.Rational(x) * den) for x in mS_q]
g_ = sp.igcd(*mS_int); mS_int = [x // g_ for x in mS_int]
print('mS computed', round(time.time()-t0, 1))
A_s = solve(sp.Poly(a, a, domain=QQ)); C_s = solve(c_a)
mS = sp.Poly(list(reversed(mS_int)), s, domain=QQ)
aS = sp.Poly(list(reversed([sp.Rational(x) for x in A_s])), s, domain=QQ)
cS_ = sp.Poly(list(reversed([sp.Rational(x) for x in C_s])), s, domain=QQ)
uS_ = sp.Poly(sp.expand(us.subs({a: aS.as_expr(), c: cS_.as_expr()})), s, domain=QQ).rem(mS)
vnum, vden = sp.fraction(vs)
vn = sp.Poly(sp.expand(vnum.subs({a: aS.as_expr(), c: cS_.as_expr()})), s, domain=QQ).rem(mS)
vd = sp.Poly(sp.expand(vden.subs({a: aS.as_expr(), c: cS_.as_expr()})), s, domain=QQ).rem(mS)
sv, tv, hv = sp.gcdex(vd, mS); assert hv.degree() == 0
vS_ = (vn * sv.quo_ground(hv.LC())).rem(mS)
print('shape found', round(time.time()-t0, 1))
# 6. exact check of the original system at the shape point modulo mS (R^2 -> s)
Hh = sp.Rational(1, 2)
X = dict(a=aS, u=uS_, c=cS_, v=vS_)
for k, e in enumerate(E):
    P = sp.Poly(e, a, u, c, v, S, domain=QQ)
    tot = sp.Poly(0, s, domain=QQ)
    for (i, j, kk, l, m), cf in P.terms():
        term = sp.Poly(cf, s, domain=QQ)
        for base, ex in ((aS, i), (uS_, j), (cS_, kk), (vS_, l), (sp.Poly(s, s, domain=QQ), m)):
            for _ in range(ex): term = (term * base).rem(mS)
        tot = (tot + term).rem(mS)
    print('eq', k, 'zero mod mS:', tot.is_zero)
    assert tot.is_zero
import mpmath as mp
mp.mp.dps = 80
rts = [r_ for r_ in sp.Poly(mS, s).real_roots()]
S0 = MID[4]**2
rho = mp.findroot(lambda x: sum(mp.mpf(int(cf)) * x**k for k, cf in enumerate(mS_int)), mp.mpf(float(S0)))
print('rho', mp.nstr(rho, 50), ' sqrt', mp.nstr(mp.sqrt(rho), 50))
for nm, P, mid in (('a', aS, MID[0]), ('u', uS_, MID[1]), ('c', cS_, MID[2]), ('v', vS_, MID[3])):
    val = sum(mp.mpf(cf.p) / cf.q * rho**k for (k,), cf in P.terms())
    print(nm, mp.nstr(val, 50), 'diff from MID %.2e' % float(abs(val - mp.mpf(mid.p) / mid.q)))
print('R diff from MID %.2e' % float(abs(mp.sqrt(rho) - mp.mpf(MID[4].p) / MID[4].q)))
pickle.dump(dict(mS=mS_int, a=aS.all_coeffs()[::-1], u=uS_.all_coeffs()[::-1], c=cS_.all_coeffs()[::-1],
                 v=vS_.all_coeffs()[::-1]), open('shape.pkl', 'wb'))
print('time', round(time.time()-t0, 1))
