/-!
# ExactOptimalityP6: the root system and the frozen isolating box

Variables `x 0 … x 4` = `a u c v R` (handoff `SPEC.md`).  The candidate centers are
`F0 = (a, u)`, `F1 = (a + c - 1/2, v)`, `F2 = (c, 3/2 - u)`, `F3 = (1 - a, 1 - u)`,
`F4 = (3/2 - a - c, 1 - v)`, `F5 = (1 - c, u - 1/2)`.  `f1 … f4` are the contact equations; `g0` is the
stationarity (equilibrium-solvability) polynomial.  The box is centred at the 50-digit decimal truncations of the
numerical root, half-width `10⁻⁴⁰` in every coordinate.
-/

namespace P6E

/-! ## The root system -/

noncomputable def f1 (a u _c _v R : ℝ) : ℝ := a ^ 2 + (1 - u) ^ 2 - R ^ 2
noncomputable def f2 (a _u c v R : ℝ) : ℝ := (a - c + 1 / 2) ^ 2 + (1 - v) ^ 2 - R ^ 2
noncomputable def f3 (_a u c _v R : ℝ) : ℝ := (1 - c) ^ 2 + (u - 1 / 2) ^ 2 - R ^ 2
noncomputable def f4 (a u c v R : ℝ) : ℝ := (1 - 2 * a - c) ^ 2 + (1 / 2 + u - 2 * v) ^ 2 - R ^ 2
noncomputable def g0 (a u c v _R : ℝ) : ℝ :=
  8 * a ^ 2 * u ^ 2 - 24 * a ^ 2 * u * v + 8 * a ^ 2 * u + 12 * a ^ 2 * v - 6 * a ^ 2
  - 16 * a * c * u ^ 2 + 16 * a * c * u * v + 20 * a * c * u - 8 * a * c * v ^ 2 + 4 * a * c * v
  - 14 * a * c + 12 * a * u ^ 2 - 8 * a * u * v - 20 * a * u + 8 * a * v ^ 2 - 8 * a * v + 15 * a
  + 8 * c ^ 2 * u ^ 2 - 24 * c ^ 2 * u * v + 4 * c ^ 2 * u + 24 * c ^ 2 * v - 12 * c ^ 2
  - 12 * c * u ^ 2 + 40 * c * u * v - 10 * c * u - 40 * c * v + 22 * c + 4 * u ^ 2 - 16 * u * v
  + 6 * u + 16 * v - 10

/-- The system as a map `ℝ⁵ → ℝ⁵` (coordinates `0 … 4` = `a u c v R`). -/
noncomputable def sys (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![f1 (x 0) (x 1) (x 2) (x 3) (x 4), f2 (x 0) (x 1) (x 2) (x 3) (x 4),
    f3 (x 0) (x 1) (x 2) (x 3) (x 4), f4 (x 0) (x 1) (x 2) (x 3) (x 4),
    g0 (x 0) (x 1) (x 2) (x 3) (x 4)]

/-- Center of the isolating box: 50-digit decimal truncations of the root. -/
def mQ : Fin 5 → ℚ :=
  ![14164494363541019153198624419244764782230119213273 / 10 ^ 50,
    73698941531713663294271705102884373233123783465141 / 10 ^ 50,
    81813775889332635527133875342209785628708636582494 / 10 ^ 50,
    75898517913822136090559479664627018030934156148368 / 10 ^ 50,
    29872706223691915876730486837455698996259748493570 / 10 ^ 50]

/-- The closed isolating box, half-width `10⁻⁴⁰` in every coordinate. -/
def Bx : Set (Fin 5 → ℝ) := {x | ∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 40}

end P6E
