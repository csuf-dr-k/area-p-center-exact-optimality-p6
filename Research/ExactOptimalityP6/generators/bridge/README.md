# Polynomial-bridge data pipeline (own code; untrusted until Lean)

Run with the conda `py311` interpreter (sympy 1.13.3, mpmath), at `nice -n 19`, from this directory.

1. `shape.py` performs the exact elimination over ℚ for the p = 6 system (`../sysdef.py`), with `S = R²`:
   - It obtains `u` from `f3 − f1`, then `v` from `4(f2 − f1) − (f4 − f1)`. Both are linear.
   - The resultant in `c` has an irreducible degree-26 factor `p26(a)`. The linear subresultant gives `c ∈ ℚ(a)`.
   - It computes `S = a² + (1 − u)²` mod `p26`, and the minimal polynomial `mS` of `S` (degree 26) from the linear dependence of its powers.
   - It derives the shape polynomials `a(s), u(s), c(s), v(s)` in `ℚ[s]/(mS)`.
   - It checks exactly that `f1 … f4, g0` vanish mod `mS` at the shape point with `R² = s`.
   - It compares numerically with the frozen midpoint `MID`; all differences are below `10⁻⁵⁰`.

   It writes `shape.pkl`. Runtime is about 25 s.
2. `../gen_bridge.py shape.pkl ../../parts/J_bridge.lean` writes the Lean part. It does the following:
   - computes the integer numerators and the 338-digit common denominator;
   - computes the exact quotients by `mS`, which have integer coefficients;
   - picks a root interval of width `10⁻⁶⁰` and emulates the kernel interval checks exactly; the relative margins are about 1;
   - checks the sign of the divided difference on `[L0², H0²]`, which lies in `[−567196011, −567196009]`.

Advisory, sympy only (not in Lean): `mS` is irreducible over ℚ, and `m52(r) = mS(r²)` is irreducible (degree 52). So `m52` is the minimal polynomial of `R6`. `mS` has 4 real roots: `0.0892…` (`= R6²`), `2.95…`, `5.99…` and `7.97…`.

Every claim used by the proof is re-checked by Lean:
- the identities by `ring`;
- the enclosures by `decide +kernel` on `PE.posB`;
- the sign change of `mS` by `norm_num`.
