# NonAttainmentP6 — research report (updated 2026-11-25)

## RESULT: finite non-attainment for p = 6 is kernel-checked (literature-free)

**Status: AXIOM-AUDITED.** The strict check passed: `verify.sh` 0, `audit_theorem.sh` 0, independent raw `#print axioms` 0, raw report present. Not RESEARCH-REVIEWED: that label requires your review. Nothing is committed.

**Main theorem.** File `P6Main.lean` (single file, imports only Mathlib):

```lean
theorem P6M.p6_finite_nonattainment :
    ∀ V : Set P6R.RealPoint, V.Finite → V ⊆ P6R.unitSquare →
      P6R.rho6 V < P6R.rho6 P6R.unitSquare
```

- Axioms: `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `admit`, `axiom` or `native_decide`.
- No literature hypothesis. Neither `MSOptimumHyp` nor any published optimality claim is used.

**Definitions used by the statement** (`P6Robust.lean`, copied verbatim into `P6Main.lean`):
- `RealPoint := ℝ × ℝ`.
- `sqDist x y := (x.1 − y.1)² + (x.2 − y.2)²`.
- `inUnitSquare x := 0 ≤ x.1 ≤ 1 ∧ 0 ≤ x.2 ≤ 1`, and `unitSquare := {x | inUnitSquare x}`.
- `coverRadii V := {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) ∧ ∀ x ∈ V, ∃ i, sqDist x (G i) ≤ s²}`.
- `rho6 V := sInf (coverRadii V)`.

**Fidelity to the frozen claim** (journal entry 3: Q = [0,1]² closed; six labeled centers in Q, not necessarily distinct; closed disks; ρ₆(V) = min over F ∈ Q⁶ of sup over x ∈ V of min_i |x − F_i|; ρ₆(∅) = 0).
- For fixed centers, the admissible radii form the interval [sup over x of D(x, F), ∞). Hence `rho6 V` is exactly inf over F of sup over x of D(x, F), which is the frozen ρ₆(V).
- For V = ∅, `coverRadii ∅ = [0, ∞)`, so `rho6 ∅ = 0`.
- The theorem asserts ρ₆(V) < ρ₆(Q) for **every** finite V ⊆ Q. That is exactly the FINITE NON-ATTAINMENT alternative, with no added hypotheses and unchanged quantifiers, domains and strictness. The dichotomy is therefore decided in favour of **non-attainment**.

### How the proof is assembled

| Component | Content | File |
|---|---|---|
| Existence and reduction | An optimal covering exists (compactness). Square symmetries and relabeling act on coverings. `p6_nonattain_of_loc`: localization at an explicitly covered threshold Rt implies finite non-attainment. | `P6Robust.lean` |
| Robust improvability | Every covering with centers within 1/2000 of the 6-digit Melissen–Schuur centers, at any radius ≤ 0.2988, has its critical points strictly improvable. Hence finite non-attainment holds there (`ms_robust`). | `P6Robust.lean` |
| Explicit cover | R₆* ≤ Rt2 = 0.298727065 (`area_cover_Rt2`, a 1,030-leaf quadtree). | `P6Robust.lean` |
| Local optimality | KKT/Lagrangian certificate with second-order moving witnesses: r² ≥ 0.29872706223690² + \|x\|²/80 on \|x\|₂ ≤ 1/500. Consequently `ms_local_loc`: radius ≤ Rt2 forces \|x_j\| ≤ 1/2700. | `P6Local.lean` |
| Lagrangian box leaf | Linearly moving witnesses, per-box KKT weights, linear interval check. Fast kernel checker on natural-number pairs (`leafF_sound`). | `P6Lag.lean`, `P6Loc.lean` |
| Localization machine | `runG`: witness, contraction, split, empty, Lagrangian leaf, region and anchor instructions, with soundness `runG_sound`. Packed encoding `runP3`. | `P6Loc.lean` |
| Global certificate | 452,646 instructions: 50,961 splits, 350,723 contractions, 11,956 witnesses, 6,199 empty boxes, 3,826 anchor exclusions, 28,977 Lagrangian leaves, and exactly 4 acceptance boxes, one per anchor-labeled Melissen–Schuur image. Split into 972 segments plus a skeleton. `glob_good`: every anchor-labeled covering of radius ≤ Rt2 satisfies any goal that holds on the acceptance boxes. | `P6Main.lean` |
| Assembly | `acc_good`: inverse symmetry and relabeling, `ms_local_loc`, then the `msBox` rounding check. `locAt_of_glob`: anchor relabeling plus the root box gives `LocAt Rt2`. Then `p6_nonattain_of_loc`. | `P6Main.lean` (`P6M`) |

**Mathematical route.** The optimum exists. It covers the square at radius R₆* ≤ Rt2. After anchor relabeling, the global certificate places it, up to a symmetry of the square, in an acceptance box around Melissen–Schuur. The local certificate then puts it inside a robust box, where every critical point is strictly improvable. That rules out finite attainment.

As a by-product, every optimal covering is, up to symmetry and relabeling, within 1/2000 of the Melissen–Schuur configuration. This is the localization statement `LocAt Rt2`. It is proved, but it is not stated as a separate exported theorem.

### Execution record

- **Environment.** Lean 4.37.0-rc1, Lake 5.0.0, Mathlib v4.37.0-rc1 (unchanged). Single file, `lake env lean`.
- **Recorded run** `run-00104`: `lake env lean Research/NonAttainmentP6/P6Main.lean` exited 0, classified PASS, 3,428 s, peak resident memory about 11.5 GB, no warnings.
- **Earlier run** `run-00103`: all 972 segments and the skeleton were accepted, but the 972-way membership proof hit the recursion limit (classified ERROR). This was fixed by grouping the segments; see the journal.
- **Raw `#print axioms` lines** (run-00104):
  - `'P6M.p6_finite_nonattainment' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'P6X.glob_good'`, `'P6M.acc_good'`, `'P6M.locAt_of_glob'` and `'P6X.runG_sound'`: the same three axioms.
- **Strict check** (`verify.sh` + `audit_theorem.sh` + independent raw `#print axioms`, each a full independent compile of about 1 hour):
  - Result: **PASS: verify=0; audit=0; raw=0; raw-report=yes**, with raw output `'P6M.p6_finite_nonattainment' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  - The progress tool then refused to snapshot the project, because the Lean sources exceeded its 50 MiB cap. I did not change the tool. Instead I gzipped my own duplicate copy of the certificate (`generators/globcert_run4.lean.gz`; its content is embedded verbatim in `P6Main.lean`).
  - The strict check was re-run on the resulting source tree, which the formal checkpoint and the conclusion require.

### Trust base and limitations

- **Generators are untrusted.** The certificate generators (`generators/gen.py`, `gen3.py`, `prune.py`, `emit4.py`) are not part of the trust base. Every instruction was re-checked in exact integer arithmetic in Python, and the Lean kernel re-checks everything. Floating-point numerics were used only to *find* certificates.
- **Kernel-checked computation.** The proof relies on `decide +kernel` over large computations, about 1 hour of kernel time. The kernel's GMP-accelerated `Nat` arithmetic is part of the standard Lean trust base; no `native_decide` is used.
- **Duplicated definitions.** `P6Main.lean` is assembled from the project sources by concatenation (`generators/build_main.py`). The source files `P6Robust.lean`, `P6Local.lean` and `P6Loc.lean` remain as separately checked components. The basic definitions `sqDist` and `inUnitSquare` exist in three namespaces (`P6R`, `P6L`, `P6X`) with identical bodies; the assembly bridges them by `rfl`.
- **Status label.** RESEARCH-REVIEWED is reserved for your review of the statement and definitions.

---

