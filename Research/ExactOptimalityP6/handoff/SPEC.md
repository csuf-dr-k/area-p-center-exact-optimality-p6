# Specification: exact global optimum and finite non-attainment for six disks covering the unit square

Prepared by Claude Code on 2026-12-07 from the user's chat request (continuation of
`Research/NonAttainmentP6`, checkpoint S0011). This is not an external handoff. It contains no code.
The user's request is the source of authority; this file only records the adopted formal reading.

## Preserved source (AXIOM-AUDITED, PROVED_PENDING_RESEARCH_REVIEW, not yet research-reviewed)

`Research/NonAttainmentP6/P6Main.lean` (SHA-256 bcab0641373eec989381ca4237682dc8023cb0a05d27d6723964f04629ebd012,
checkpoint S0011): `P6M.p6_finite_nonattainment`, `P6X.glob_good` (global localization certificate, 452,646
instructions, 972 segments), `P6M.acc_good`, `P6M.locAt_of_glob`, `P6L.ms_local_loc`, `P6L.ms_local_optimality`,
`P6L.LocalCert.sound`, `P6R.area_cover_Rt2`. These are reused unchanged; the original project is not modified.

## Definitions (verbatim from P6Main.lean, namespace P6R)

- `RealPoint := ℝ × ℝ`, `sqDist x y := (x.1 - y.1)^2 + (x.2 - y.2)^2` (Euclidean, squared).
- `inUnitSquare x := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1`, `unitSquare := {x | inUnitSquare x}` (closed).
- `coverRadii V := {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) ∧ ∀ x ∈ V, ∃ i, sqDist x (G i) ≤ s^2}`
  (six labeled closed disks of common radius s, centers in the square, repeats allowed).
- `rho6 V := sInf (coverRadii V)`; rho6 ∅ = 0.

## The exact algebraic candidate (Melissen–Schuur configuration)

Unknowns `x = (a, u, c, v, R)` (`Fin 5 → ℝ`, in this order). Centers
F0 = (a, u), F1 = (a + c − 1/2, v), F2 = (c, 3/2 − u), F3 = (1 − a, 1 − u), F4 = (3/2 − a − c, 1 − v), F5 = (1 − c, u − 1/2).
System `sys x = 0`:

    f1 = a² + (1 − u)² − R²
    f2 = (a − c + 1/2)² + (1 − v)² − R²
    f3 = (1 − c)² + (u − 1/2)² − R²
    f4 = (1 − 2a − c)² + (1/2 + u − 2v)² − R²
    g  = 8a²u² − 24a²uv + 8a²u + 12a²v − 6a² − 16acu² + 16acuv + 20acu − 8acv² + 4acv − 14ac + 12au² − 8auv − 20au
         + 8av² − 8av + 15a + 8c²u² − 24c²uv + 4c²u + 24c²v − 12c² − 12cu² + 40cuv − 10cu − 40cv + 22c + 4u² − 16uv
         + 6u + 16v − 10

f1..f4 are the contact equations (all twelve contact distances of the candidate reduce to them). g = 0 is the
stationarity condition: it is the solvability condition of the equilibrium (KKT) equations of the candidate's
contact structure (derived by own symbolic elimination). The box `Bx` is closed, with half-width 10⁻⁴⁰ in every
coordinate, centered at the 50-digit decimal truncations of the numerical root

    a ≈ 0.14164494363541019153198624419244764782230119213273
    u ≈ 0.73698941531713663294271705102884373233123783465141
    c ≈ 0.81813775889332635527133875342209785628708636582494
    v ≈ 0.75898517913822136090559479664627018030934156148368
    R ≈ 0.29872706223691915876730486837455698996259748493570

`R6` is the R-coordinate of the unique solution of `sys x = 0` in `Bx` (uniqueness is part of the claim).

## Claims to prove (frozen)

E2. `∃! x, x ∈ Bx ∧ sys x = 0`.
E3. The six centers of that solution lie in the closed unit square and cover it with closed disks of radius R6.
E4/E5. Every six-center covering of the closed unit square (centers in the square, and separately centers anywhere in
     the plane) has radius ≥ R6; no symmetry of the competing configuration is assumed.
E6. `rho6 unitSquare = R6`, `IsLeast (coverRadii unitSquare) R6`; for every finite `V ⊆ unitSquare`,
    `rho6 V < R6`; and `IsLeast {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, ∀ x, inUnitSquare x → ∃ i, sqDist x (G i) ≤ s^2} R6`
    (unrestricted centers, reduced to the square by projection).
E1 (export). `P6R.LocAt Rt2` and the certified enclosure `0.29872706223690 ≤ rho6 unitSquare ≤ Rt2 = 0.298727065`.
Also: a self-contained headline stating the result for every solution in `Bx` (no `Classical.choose`), and rational
bounds on R6. A univariate minimal polynomial for R6 is desirable, not required.

## Policy

Kernel-only proofs: no `sorry`, `admit`, `axiom`, `native_decide`, no literature optimality hypothesis. Allowed
axioms: `propext`, `Classical.choice`, `Quot.sound`. Do not regenerate the global localization certificate unless
a genuinely new proof obligation makes it unavoidable. Do not modify the original project. Prefer modular imports;
any Lake configuration change needs the user's approval.

## Edge cases

- s < 0 is excluded by `coverRadii` (`0 ≤ s`); disks are closed (`≤ s^2`); centers may coincide.
- Symmetries of the square and relabelings of the centers are handled inside the proof.
- Centers outside the square: clamping each coordinate into [0,1] never increases the distance to a point of the square.
- `V = ∅`: rho6 ∅ = 0 < R6.
