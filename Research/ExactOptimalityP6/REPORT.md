# ExactOptimalityP6 — research report (2026-12-07)

## RESULT

**Status: AXIOM-AUDITED** (journal status `PROVED_PENDING_RESEARCH_REVIEW`; formal checkpoints S0001–S0003 for the components, S0004 for the final file).

- **Objective (1), the exact global optimum:** the least radius of six congruent closed disks covering the closed unit square is `R6 ≈ 0.29872706223691915876730486837455698996259748493570`. This holds with centers in the square and with centers anywhere in the plane.
- **Objective (2), finite non-attainment at that radius:** every finite `V ⊆ [0,1]²` has `ρ₆(V) < R6`, in both formulations.
- `R6` is the last coordinate of the unique zero of an explicit polynomial system in an explicit rational box of half-width `10⁻⁴⁰`. It is also a root of an explicit degree-52 integer polynomial `m52(r) = mS(r²)`, and the only root of that polynomial in `[0.2987270622369191, 0.2987270622369192]`.
- The strict check passed on the final file `P6EMain.lean` for `P6E.final`: `verify.sh` 0, `audit_theorem.sh` 0, independent raw `#print axioms` 0, raw report present. Runs `run-00018-verify` (3,461 s), `run-00019-audit` (3,483 s) and `run-00020-raw-axioms` (3,164 s); formal checkpoint S0004.
- The axioms are exactly `[propext, Classical.choice, Quot.sound]`, for `P6E.final` and for every component theorem printed in the file.
- **Reuse, nothing regenerated:**
  - The global localization certificate of `NonAttainmentP6` (452,646 instructions, 972 segments) is reused unchanged through `P6M.locAt_of_glob`, `P6X.glob_good` and `P6M.globAcc_good`.
  - `P6M.p6_finite_nonattainment` is reused unchanged.
  - The original project and its S0011 source (`P6Main.lean`, sha256 `bcab0641…d012`) are not modified.
- No `sorry`, `admit`, `native_decide` or additional axiom, and no literature optimality hypothesis.
- No configuration change.
- RESEARCH-REVIEWED is not claimed: it requires your review.
- Nothing is committed to Git.

**Final theorem** (`parts/L_final.lean`, in `P6EMain.lean`; no `Classical.choose` in the statement):

```lean
theorem P6E.final : ∃ x : Fin 5 → ℝ, (x ∈ Bx ∧ sys x = 0) ∧ (∀ y : Fin 5 → ℝ, y ∈ Bx ∧ sys y = 0 → y = x) ∧
    P6R.rho6 P6R.unitSquare = x 4 ∧ IsLeast (P6R.coverRadii P6R.unitSquare) (x 4) ∧ P6R.OptimalAt (x 4) ∧
    (∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → P6R.rho6 V < x 4) ∧
    rho6Plane P6R.unitSquare = x 4 ∧ IsLeast (coverRadiiPlane P6R.unitSquare) (x 4) ∧
    (∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → rho6Plane V < x 4) ∧
    (2987270622369191 / 10 ^ 16 : ℝ) ≤ x 4 ∧ x 4 ≤ (2987270622369192 / 10 ^ 16 : ℝ) ∧
    mS (x 4 ^ 2) = 0 ∧ m52 (x 4) = 0 ∧
    (∀ r : ℝ, (2987270622369191 / 10 ^ 16 : ℝ) ≤ r → r ≤ (2987270622369192 / 10 ^ 16 : ℝ) →
      m52 r = 0 → r = x 4) ∧
    P6R.LocAt ((P6R.Rt2 : ℚ) : ℝ)
```

So `x 4 = R6` is:
- `ρ₆(Q)`: the infimum of the covering radii, and also the least covering radius, attained by an explicit configuration `Fs`;
- the optimum with unrestricted centers (`rho6Plane`, `coverRadiiPlane`);
- strictly larger than `ρ₆(V)` for every finite `V ⊆ Q`, in both formulations;
- a root of `m52`, and the only root of `m52` in the 16-digit enclosure.

The theorem also exports the localization `P6R.LocAt Rt2` (E1).

**Self-contained headline** (`parts/J_main.lean`):

```lean
theorem P6E.headline : ∃ x : Fin 5 → ℝ, (x ∈ Bx ∧ sys x = 0) ∧
    (∀ y : Fin 5 → ℝ, y ∈ Bx ∧ sys y = 0 → y = x) ∧
    P6R.rho6 P6R.unitSquare = x 4 ∧
    ∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → P6R.rho6 V < x 4
```

## 1. Claim (frozen at intake, journal entry 3; `handoff/SPEC.md`)

**Covering problem.** Six closed disks share a radius `s ≥ 0`. Their labeled centers `G : Fin 6 → ℝ²` are allowed to coincide. The disks must cover a set `V`.
- `coverRadii V` is the set of feasible radii with centers in the closed unit square `Q = [0,1]²`.
- `ρ₆(V) = sInf (coverRadii V)`.
- The plane variant allows centers anywhere.

**Candidate.** Unknowns `x = (a, u, c, v, R)`. The centers are:
- `F0 = (a, u)`
- `F1 = (a + c − 1/2, v)`
- `F2 = (c, 3/2 − u)`
- `F3 = (1 − a, 1 − u)`
- `F4 = (3/2 − a − c, 1 − v)`
- `F5 = (1 − c, u − 1/2)`

The candidate satisfies the system below. Here `f1…f4` are the contact equations, and `g` is the degree-4 stationarity polynomial, the solvability condition of the equilibrium equations.

```
f1 = a² + (1 − u)² − R²
f2 = (a − c + 1/2)² + (1 − v)² − R²
f3 = (1 − c)² + (u − 1/2)² − R²
f4 = (1 − 2a − c)² + (1/2 + u − 2v)² − R²
g  = 0
```

`Bx` is the closed box of half-width `10⁻⁴⁰` around the 50-digit truncations of the numerical root. `R6` is the `R`-coordinate of the unique root in `Bx`.

**Claims:**
- **E2:** `∃! x ∈ Bx, sys x = 0`.
- **E3:** the six centers lie in `Q` and cover `Q` at radius `R6`.
- **E4/E5:** every six-center covering of `Q`, with centers in `Q` or anywhere, has radius `≥ R6`. No symmetry of the competitor is assumed.
- **E6:** the following all hold:
  - `ρ₆(Q) = R6`;
  - `IsLeast (coverRadii Q) R6`;
  - every finite `V ⊆ Q` has `ρ₆(V) < R6`;
  - the plane `IsLeast` and its consequences.
- **E1 (export):** `P6R.LocAt Rt2` and `0.29872706223690 ≤ ρ₆(Q) ≤ Rt2`.
- **Optional:** a univariate minimal polynomial (desirable, not required).

**Edge cases:**
- `s < 0` is excluded.
- The disks are closed.
- Centers may coincide.
- `V = ∅` gives `0 < R6`.
- Clamping a center into `Q` never increases its distance to a point of `Q`.

## 2. Exact Lean definitions

`RealPoint`, `sqDist`, `inUnitSquare`, `unitSquare`, `coverRadii`, `rho6`, `OptimalAt`, `LocAt`, `Rt2`, `msBox` are the definitions `P6R.*` of `Research/NonAttainmentP6/P6Main.lean` (included verbatim in `P6EMain.lean`):

```lean
abbrev RealPoint := ℝ × ℝ
def sqDist (x y : RealPoint) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2
def inUnitSquare (x : RealPoint) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1
def unitSquare : Set RealPoint := {x | inUnitSquare x}
def coverRadii (V : Set RealPoint) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) ∧ ∀ x ∈ V, ∃ i : Fin 6, sqDist x (G i) ≤ s ^ 2}
noncomputable def rho6 (V : Set RealPoint) : ℝ := sInf (coverRadii V)
def OptimalAt (R : ℝ) : Prop :=
  (∃ F : Fin 6 → RealPoint, (∀ i, inUnitSquare (F i)) ∧
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) ∧
  (∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) →
    ∀ r : ℝ, 0 ≤ r → (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) → R ≤ r)
def LocAt (Rt : ℝ) : Prop :=
  ∀ F : Fin 6 → RealPoint, (∀ i, inUnitSquare (F i)) → ∀ r : ℝ, 0 ≤ r → r ≤ Rt →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ r ^ 2) →
    ∃ b : Bool × Bool × Bool, ∃ π : Equiv.Perm (Fin 6), ∀ i, inRect (msBox i) (symm b (F (π i)))
def Rt2 : ℚ := 298727065 / 1000000000
```

New definitions (`parts/A_defs.lean`, `C_root.lean`, `J_main.lean`, `J_bridge.lean`):

```lean
def f1 (a u _c _v R : ℝ) : ℝ := a ^ 2 + (1 - u) ^ 2 - R ^ 2
def f2 (a _u c v R : ℝ) : ℝ := (a - c + 1 / 2) ^ 2 + (1 - v) ^ 2 - R ^ 2
def f3 (_a u c _v R : ℝ) : ℝ := (1 - c) ^ 2 + (u - 1 / 2) ^ 2 - R ^ 2
def f4 (a u c v R : ℝ) : ℝ := (1 - 2 * a - c) ^ 2 + (1 / 2 + u - 2 * v) ^ 2 - R ^ 2
def g0 (a u c v _R : ℝ) : ℝ := 8 * a ^ 2 * u ^ 2 - 24 * a ^ 2 * u * v + …   -- SPEC.md, term for term
def sys (x : Fin 5 → ℝ) : Fin 5 → ℝ := ![f1 (x 0) … (x 4), f2 …, f3 …, f4 …, g0 …]
def mQ : Fin 5 → ℚ := ![…]   -- the 50-digit truncations of SPEC.md
def Bx : Set (Fin 5 → ℝ) := {x | ∀ i, |x i - (mQ i : ℝ)| ≤ 1 / 10 ^ 40}
theorem C0 : ∃! x : Fin 5 → ℝ, x ∈ Bx ∧ sys x = 0
noncomputable def xs := Classical.choose C0.exists;  def R6 := xs 4  (aS uS cS vS = xs 0 … xs 3)
def coverRadiiPlane (V : Set RealPoint) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, ∀ x ∈ V, ∃ i : Fin 6, sqDist x (G i) ≤ s ^ 2}
noncomputable def rho6Plane (V : Set RealPoint) : ℝ := sInf (coverRadiiPlane V)
def mS (s : ℝ) : ℝ := 70556640625 - 5762421875000 * s + … + 513567385819545600000000 * s ^ 26
def m52 (r : ℝ) : ℝ := mS (r ^ 2)
```

`msBox i` is the square of half-width `1/2000` around the 6-decimal Melissen–Schuur center `msCenter i`. `symm b` ranges over the eight symmetries of the square.

## 3. Proof structure

| Stage | Content | Key declarations | Status |
|---|---|---|---|
| E2 / C0 | Existence and uniqueness of the root in `Bx`, by a Banach contraction. The verified rational interval evaluator `PE` is reused from P8/P9, together with an exact slope matrix and a rational preconditioner. Contraction `≤ 10⁻²⁰`, center residual `≤ 10⁻⁴⁵`. | `P6E.C0` (`P6EA.lean`) | AXIOM-AUDITED (S0001) |
| E4a / S1 | Exact equilibrium stress: 9 symmetric polynomial weights on 20 contact pairs, each weight a product of factors that are positive at the root (`rpos`, kernel interval checks). The 22 equilibrium equations hold as exact identities modulo `g0`. `stress_id` holds for arbitrary centers `G` and moving contact points. If the 20 contact distances are `≤ s`, then `R6² ≤ s`. | `P6E.S1` (`P6EB.lean`) | AXIOM-AUDITED (S0002) |
| E4b / NF | Near field: every covering of `Q` at radius `r ≥ 0` whose centers lie in `P6R.msBox` (center `i` in box `i`) has `R6 ≤ r`. There are 10 moving witnesses: 6 side tie points, 2 corners, and 2 circumcenters lying in `Q` and nearest to their owners. 68 Taylor-centred kernel interval conditions, minimum relative margin 0.936. | `P6E.NF` (`P6EC.lean`) | AXIOM-AUDITED (S0002) |
| E3 / cover | The six exact centers `Fs` lie in `Q` and cover `Q` at `R6`. Each clipped nearest-center Voronoi cell is a convex polygon; there are 26 vertices, 2 of them interior circumcenters. The fan/triangle lemma (from `QinghuaExactOptimality`) is used, with exact contact-vertex distances (`linear_combination hf_k`) and 48 kernel interval sign checks. | `P6E.cover`, `P6E.Fs_sq` (`P6ED.lean`) | AXIOM-AUDITED (S0003) |
| E1 / LOC | `P6R.LocAt Rt2`: every covering of `Q` of radius `≤ Rt2 = 0.298727065` lies in the `msBox` rectangles after a symmetry and a relabelling. It reuses the global certificate of `NonAttainmentP6` unchanged: `P6M.locAt_of_glob (P6X.glob_good P6M.LocGoal (P6M.globAcc_good P6M.LocGoal (fun _ h => h)))`. | `P6E.locRt2` (`parts/K_loc.lean`) | AXIOM-AUDITED (final file) |
| E5 / lower | If `r ≤ Rt2`, LOC and `P6R.cover_transfer` move the covering into the boxes, and NF gives `R6 ≤ r`. Otherwise `R6 < Rt2 < r`. | `P6E.lower` | AXIOM-AUDITED (final file) |
| E6 | `optimalAt := ⟨⟨Fs, Fs_sq, cover⟩, lower⟩`; `rho6_eq` (via `P6R.rho6_square_eq`); `isLeast`; `finite_lt` (rewrites `P6M.p6_finite_nonattainment` with `rho6_eq`). The plane versions `lowerPlane`, `plane_eq`, `isLeastPlane`, `plane_finite_lt` clamp centers into `Q` (`clamp_le`). `encl`, `rho6_bounds`, `Fs_box`, `headline`. | `parts/J_main.lean`, `parts/M_extra.lean` | AXIOM-AUDITED (final file) |
| BRIDGE | `mS (R6²) = 0` and `m52 R6 = 0`, with uniqueness in the enclosure (see below). | `P6E.bridge` (`parts/J_bridge.lean`) | AXIOM-AUDITED (final file) |
| FINAL | All of the above in one statement, with no `Classical.choose`. | `P6E.final` (`parts/L_final.lean`) | AXIOM-AUDITED (S0004) |

**Mathematical route.**
1. **Upper bound.** The exact configuration `Fs` covers `Q` at `R6` (E3).
2. **Lower bound.** Let `G` cover `Q` at radius `r`. If `r ≤ Rt2`, the reused global localization certificate puts `G`, after one of the eight symmetries and a relabelling, into the `msBox` rectangles. Symmetries preserve coverings (`P6R.cover_transfer`). In the boxes, the 10 witnesses (6 side tie points, 2 corners, 2 circumcenters) lie in `Q`, and each is nearest to its designated owners. So the covering satisfies the 20 contact inequalities at `s = r²`, and the stress identity gives `R6² ≤ r²`. If `r > Rt2`, then `r > R6` directly, because `R6 < 0.2987270622369192 < Rt2`.
3. Hence `OptimalAt R6`, so `ρ₆(Q) = R6` and the least radius is `R6`.
4. **Finite non-attainment.** `P6M.p6_finite_nonattainment` states `ρ₆(V) < ρ₆(Q)` unconditionally (it is itself derived from the same global certificate). Rewriting with `ρ₆(Q) = R6` gives `ρ₆(V) < R6`.
5. **Plane.** Clamping each coordinate of a center into `[0,1]` never increases its distance to a point of `Q`, so `coverRadiiPlane V = coverRadii V` for `V ⊆ Q`.

**The polynomial bridge** (optional E2 item; new technique adapted from the p = 8 project):
1. Exact elimination over ℚ (sympy, `generators/bridge/shape.py`):
   - `f3 − f1` is linear in `u`, which gives `u = a² − c² + 2c − 1/4`.
   - `4(f2 − f1) − (f4 − f1)` is then linear in `v`.
   - Two bivariate polynomials in `(a, c)` remain. Their resultant in `c` has an irreducible degree-26 factor `p26(a)` that vanishes at the root.
   - The linear subresultant gives `c ∈ ℚ(a)`, and `S = R² = a² + (1 − u)²` lies in `ℚ(a)`.
   - The linear dependence among the powers of `S` in `ℚ(a)` gives `mS`, of degree 26. `mS` is irreducible over ℚ (sympy), so `ℚ(S) = ℚ(a)`.
   - The shape lemma `a, u, c, v ∈ ℚ[S]/(mS)` holds with integer numerators of degree 25 and a 338-digit common denominator `D`.
   - All five equations vanish modulo `mS`; this was checked exactly over ℚ.
   - `m52(r) = mS(r²)` is irreducible (sympy), so it is the minimal polynomial of `R6` (advisory, not in Lean).
2. In Lean, `id1 … idg` state `numerator = quotient · mS s`, checked by `ring`. So whenever `0 ≤ s` and `mS s = 0`, the shape point `(pA s/D, pU s/D, pC s/D, pV s/D, √s)` solves `sys`.
3. `mS` changes sign on an interval of width `10⁻⁶⁰` (`norm_num`). By the intermediate value theorem it has a root `ρ` there. Kernel interval evaluation puts the shape point at `ρ` in `Bx`; for the `√` coordinate, `Real.le_sqrt` and `Real.sqrt_le_left` are used with squared bounds.
4. `C0` uniqueness gives `xs = xr ρ`. So `R6 = √ρ`, `R6² = ρ` and `mS (R6²) = 0`.
5. `mS r − mS s = (r − s)·DQ(r, s)`. A kernel interval check gives `DQ ∈ [−567196011, −567196009]` on `[L0², H0²]²`, where `[L0, H0] = [0.2987270622369191, 0.2987270622369192]`. So `R6²` is the only root of `mS` there, and `R6 > 0` is the only root of `m52` in `[L0, H0]`.
6. Why the earlier PSLQ search missed it: `mS` has 27-digit coefficients, beyond the `10¹⁴` coefficient bound of that search.

## 4. Execution record

**Environment:**
- Lean 4.37.0-rc1 (commit `0b77e12952ad`), Lake 5.0.0, Mathlib `0d8633efc105`. All are pinned; nothing was installed, updated or reconfigured.
- Every command ran at `nice -n 19`.
- Python generators ran under conda `py311` (sympy 1.13.3, mpmath). They are untrusted: Lean re-checks everything they produce.

**Component checks** (each a full `researchctl check`: `verify.sh` + `audit_theorem.sh` + independent raw `#print axioms`):

| Theorem | File | Runs | Result | Checkpoint |
|---|---|---|---|---|
| `P6E.C0` | `P6EA.lean` | 00001–00004 | PASS (verify 0, audit 0, raw 0) | S0001 |
| `P6E.S1` | `P6EB.lean` | 00005–00008 | PASS | S0002 |
| `P6E.NF` | `P6EC.lean` | 00009–00012 | PASS | S0002 |
| `P6E.cover` | `P6ED.lean` | 00013–00016 | PASS | S0003 |

The stage files `P6EA`–`P6ED` start with `parts/P_stub.lean`, a verbatim copy of the needed `P6R` definitions. The final file instead includes the whole of `P6Main.lean`.

**Final file** `P6EMain.lean` (`generators/build_main.py`):
- Contents: `P6Main.lean` verbatim (its sha256 is checked), followed by the parts A_defs, B_iv, C_rootdata, C_root, D_root, E_stress, F_geom, G_nf, H_fan, I_cover, K_loc, J_main, J_bridge, M_extra and L_final.
- Size: 29,631,136 bytes, sha256 `cb885830f81a61abd734495128cd5b86f94c8eaa9beadf567c8b6d07f290df54`.

**Runs on the final file:**
- `run-00017` was the final file **before** the bridge, M_extra and the extended `final`: `nice -n 19 python3 tools/researchctl.py lean Research/ExactOptimalityP6 --file P6EMain.lean --timeout 14400`. Exit 0, PASS, 3,039 s, no warnings or errors. All 22 printed theorems, including `P6M.locAt_of_glob`, `P6M.p6_finite_nonattainment`, `P6E.final`, `P6E.locRt2` and `P6E.lower`, depend only on `[propext, Classical.choice, Quot.sound]`.
- The new parts were pre-tested in scratch copies outside the project:
  - `J_bridge` on top of A..D: exit 0, no messages, 207 s.
  - All new parts on top of the `K_locstub` development stub: exit 0. The only messages were the two expected `sorry` warnings of the stub, which is not part of the final file.
- **Strict check** on the final file: `nice -n 19 /usr/bin/python3 tools/researchctl.py check Research/ExactOptimalityP6 --file P6EMain.lean --theorem P6E.final --timeout 14400`. Result: `PASS: verify=0; audit=0; raw=0; raw-report=yes`.
  - `run-00018-verify`: exit 0, 3,461 s, `RESULT: PASSED (no errors or warnings)`.
  - `run-00019-audit`: exit 0, 3,483 s, `RESULT: PASSED (no unauthorized axioms)` for `P6E.final`.
  - `run-00020-raw-axioms`: exit 0, 3,164 s, the output below.
  - The formal checkpoint S0004 records `P6EMain.lean` with sha256 `cb885830…df54`, the same file that was checked.
- **Statement printout:** a scratch copy of the exact final file with `#check`/`#print` appended, compiled outside the project. Its output is in `deliverables/stmt_print.txt`. Result: exit 0, 3,300 s, peak 17.7 GB, no warnings or errors. The elaborated statements of `final`, `headline`, `bridge`, `isLeast`, `isLeastPlane`, `encl`, `lower`, `lowerPlane`, `finite_lt`, `plane_finite_lt`, `C0`, `NF`, `cover`, `locRt2` and `P6M.p6_finite_nonattainment` are all as in §2 and this report. So are the bodies of `R6`, `xs`, `sys`, `f1`–`f4`, `g0`, `mQ`, `Bx`, `Fs`, `coverRadiiPlane`, `rho6Plane`, `m52`, `mS` and the `P6R` definitions. `g0` was compared term by term with `SPEC.md`; `mS` with `deliverables/mS_coefficients.txt` (checked by script).

## 5. Axioms

Raw `#print axioms` output from the final file (`run-00020-raw-axioms.txt`, verbatim):

```
'P6X.runG_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6X.glob_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6M.acc_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6M.locAt_of_glob' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6M.p6_finite_nonattainment' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.final' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.rho6_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.finite_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.isLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.optimalAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.plane_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.isLeastPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.plane_finite_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.lowerPlane' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.rho6_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.encl' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.Fs_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.locRt2' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.NF' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.S1' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.C0' depends on axioms: [propext, Classical.choice, Quot.sound]
'P6E.final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Policy: only `propext`, `Classical.choice` and `Quot.sound` are allowed. **Audit result: PASS.**
- `native_decide` is not used, so there is no `Lean.ofReduceBool`.
- All large computations are `decide +kernel` checks run by the kernel: the reused global certificate, the near-field and cover sign checks, and the bridge enclosures.

## 6. Fidelity review (Lean statement vs. frozen claim)

**Definitions:**
- `P6R.*` is included byte for byte from the S0011 source; `build_main.py` checks its sha256.
- `sys`, `f1…f4` and `g0` match `SPEC.md` term for term. `g0` was compared with `generators/sysdef.py`, which also produced every certificate.
- `mQ` holds the 50-digit truncations listed in `SPEC.md`, digit for digit. `Bx` is closed, with half-width `10⁻⁴⁰`.

**Quantifiers and domains:**
- `IsLeast (coverRadii unitSquare) (x 4)` means that `x 4 ≥ 0`, that it is feasible, and that it lies below every feasible radius. Competitors are arbitrary `G : Fin 6 → RealPoint` with centers in `Q`.
- No symmetry, ordering or distinctness of the competitor's centers is assumed: `lower` takes any `G` with `∀ i, inUnitSquare (G i)`. Symmetries and relabellings are produced inside the proof (`locRt2`).
- Finite non-attainment uses `V.Finite` and `V ⊆ unitSquare` exactly as in `P6M.p6_finite_nonattainment`. The empty set is included.
- **Plane version:** `coverRadiiPlane` drops only the condition `∀ i, inUnitSquare (G i)`.

**Strictness:** `<` in non-attainment and `≤` in the covering are exactly as in the claim.

**Existential packaging:** `final` quantifies over `x` with `x ∈ Bx ∧ sys x = 0` and uniqueness, so no `Classical.choose` appears in the statement. `headline` has the same form.

**Bridge:**
- `mS` and `m52` are explicit integer polynomials. Lean proves only the root and uniqueness claims.
- That `m52` is the minimal polynomial (irreducibility) is a sympy computation and is not formalized.

**No hypotheses were added and no statement was changed.** `final`, `lower`, `NF`, `S1` and `cover` take no hypotheses beyond the frozen claim's. The conditional internal results (`NF`'s box hypothesis, `S1`'s contact inequalities) are discharged by kernel-checked proofs.

**Erratum to the journal's conclusion entry.** The `--fidelity` text of the `proved` conclusion paraphrased the reused `P6R` definitions inexactly: it said "Euclidean distance via Real.sqrt" and "the set of r>0". The exact definitions, given in §2 and in `deliverables/stmt_print.txt`, use `sqDist x c ≤ s ^ 2` (no square root) and `0 ≤ s`. The journal is closed after the conclusion and rejects further notes (`researchctl: ERROR: Project already concluded`), so the correction is recorded here. Nothing proved changes: the definitions are the audited ones, and the Lean statement, the checked file (sha256 `cb885830…df54`) and the strict-check results stand.

## 7. Limitations and trust base

- **Trust base:**
  - the Lean 4.37.0-rc1 kernel, including its GMP-accelerated `Nat` arithmetic used by `decide +kernel`;
  - Mathlib;
  - the elaborator, for the parts it checks.

  The Python generators are untrusted: each fact they produce is re-checked in Lean.
- **Recompilation of the reused proof.** The final file is a single combined file. It includes `P6Main.lean` verbatim, so each compile re-checks the global certificate (about 50 min, about 12 GB).
  - A modular import (`import` of a precompiled `P6Main` module) would need a new `lean_lib` stanza in `lakefile.toml`, which requires your approval.
  - With that change, the new parts would compile in about 10 min against the cached module.
- **Minimal polynomial.** Lean proves that `R6` is a root of `m52(r) = mS(r²)`, and that it is the only root in `[0.2987270622369191, 0.2987270622369192]`.
  - That `mS` and `m52` are irreducible over ℚ, so that `m52` is the minimal polynomial of `R6`, is a sympy computation only.
  - `mS` has 27-digit coefficients. It is reported in full in `parts/J_bridge.lean` and in the review package.
- **Uniqueness of the optimal configuration** is not claimed. The final theorem identifies the optimal radius, not the set of optimal coverings. The localization shows only that optimal coverings lie, up to symmetry, in the `msBox` rectangles.
- **Stage files.** `P6EA.lean`–`P6ED.lean` were the development stages of S0001–S0003. They contain `P_stub` instead of `P6Main`.
  - Every part in the final file is byte-identical to the version checked in a stage file, with one exception: `D_root` was extended after S0002 by the explicit centers `F0 … F5`, `Fs`. `P6EB` and `P6EC` used the earlier version; `P6ED` and the final file use the later one.
  - The authoritative artifact is `P6EMain.lean`, which is checked as a whole.
- **Advisory numerics.** The following figures are generator output and are not used by any proof:
  - the root's distance from the box center (below `10⁻⁵⁰` in every coordinate);
  - the interval margins (relative margin 0.936 for the near field, and about 1 for the bridge enclosures);
  - the circumradius margin `R6² − r² ≈ 0.0018` of the interior Voronoi vertices.

## 8. Files

Everything is under `Research/ExactOptimalityP6/`:
- `handoff/SPEC.md` — the frozen claim.
- `exactopt_p6_spec.zip` — the intake archive of `SPEC.md`.
- `P6EMain.lean` — **the final file** (checked).
- `P6EA.lean` … `P6ED.lean` — stage files (checked at S0001–S0003).
- `parts/`:
  - `A_defs` — system and box.
  - `B_iv` — the interval evaluator (verbatim from P8/P9).
  - `C_rootdata`, `C_root` — C0.
  - `D_root` — bounds, exact equations, `rpos`, centers `Fs`.
  - `E_stress` — S1.
  - `F_geom` — P8 near-field geometry, verbatim.
  - `G_nf` — NF.
  - `H_fan` — the fan lemma of `QinghuaExactOptimality`, verbatim.
  - `I_cover` — E3.
  - `K_loc` — `locRt2`, from the reused certificate.
  - `J_main` — E5/E6.
  - `J_bridge` — the polynomial bridge.
  - `M_extra` — the plane `IsLeast` and the E1 enclosure.
  - `L_final` — `final` and the `#print axioms` lines.
  - `P_stub`, `K_locstub` — development stubs, never in the final file. `K_locstub` contains `sorry` by design.
- `generators/`:
  - `sysdef.py`, `pe.py`, `gen_root.py`, `gen_stress.py`, `gen_nf.py`, `gen_cover.py`, `gen_bridge.py`, `bridge/` (`shape.py`, `shape.pkl`, `README.md`), `build.py`, `build_main.py`.
  - All are own code. Several are adapted from the P8 and P9 generators, as noted in their headers.
- `deliverables/`:
  - `stmt_print.txt` — the elaborated statements and definitions.
  - `mS_coefficients.txt` — the 27 integer coefficients of `mS` (ascending), identical to `parts/J_bridge.lean`.
  - `source_manifest.sha256` — sha256 of 39 files: every `.lean` file and part, the generators and bridge data, `handoff/SPEC.md`, the intake zip, the two deliverables above, and the reused `Research/NonAttainmentP6/P6Main.lean` (still `bcab0641…d012`). Paths are relative to `~/lean-proofs/MathResearch`; check it with `sha256sum -c Research/ExactOptimalityP6/deliverables/source_manifest.sha256` (all OK at S0004).
- `.autonomy/` — journal, logs, checkpoints. `PROGRESS.md` is generated from the journal.

**To recheck the final result:**

```bash
cd ~/lean-proofs/MathResearch
```

```bash
nice -n 19 ./verify.sh Research/ExactOptimalityP6/P6EMain.lean
```

```bash
nice -n 19 ./audit_theorem.sh Research/ExactOptimalityP6/P6EMain.lean P6E.final
```

Each command takes about 50 min.
