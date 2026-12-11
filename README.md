# Exact Global Optimality and Finite Non-Attainment
## The Continuous Six-Center Problem on the Unit Square

This repository contains machine-verified mathematical proofs
for the continuous Euclidean six-center problem on the closed
unit square.

## 1. Mathematical results

Let Q = [0,1]^2, and let rho_6(V) denote the minimum radius
required to cover a demand set V by six congruent closed disks.

The formal proof establishes:

- Exact global optimality of the six-center covering of Q.
- The optimal radius is approximately
  0.29872706223691915876730486837455698996259748493570.
- For every finite subset V of Q, including the empty set,
  rho_6(V) < rho_6(Q).
- The same results hold when facility locations are unrestricted
  in the Euclidean plane.
- The optimal radius is a root of an explicit integer polynomial
  of degree 52 and is its unique root in the rational interval
  [0.2987270622369191, 0.2987270622369192].

No published global optimality theorem is assumed.

## 2. Independent formal verification

The authoritative proof is:

[Research/ExactOptimalityP6/P6EMain.lean](Research/ExactOptimalityP6/P6EMain.lean)

This is a self-contained Lean source file importing only Mathlib.
All computational certificates required by the proof are embedded
in this file.

### Requirements

- Linux with a 64-bit architecture (the original environment).
- Elan, the Lean toolchain manager.
- Git.
- Internet access for downloading Lean and Mathlib.
- Approximately 24-32 GB of RAM recommended.
- Sufficient disk space for the Mathlib dependency and its cache.

The original verification required approximately one hour per
complete Lean check. An elaborated statement verification run
used approximately 17.7 GB of peak resident memory.

### Verification commands

After installing Elan, execute:

```bash
git clone https://github.com/csuf-dr-k/area-p-center-exact-optimality-p6.git
cd area-p-center-exact-optimality-p6
lake exe cache get
lake env lean Research/ExactOptimalityP6/P6EMain.lean
```

The repository pins the Lean toolchain and Mathlib dependency.

Successful verification requires Lean to complete without errors.
The source file also prints the axiom dependencies of the principal
theorems.

No Python environment, commercial optimization software, custom
verification script, or AI-assisted research platform is required
for formal verification.

### Separate finite non-attainment proof

The earlier standalone proof can also be checked independently:

```bash
lake env lean Research/NonAttainmentP6/P6Main.lean
```

This additional check is optional because the complete exact
optimality proof already incorporates this result.

## 3. Principal Lean theorems

| Declaration | Mathematical result |
|---|---|
| P6E.final | Combined exact optimality, non-attainment, localization, and algebraic characterization |
| P6E.headline | Exact optimality and finite non-attainment |
| P6E.C0 | Existence and uniqueness of the defining polynomial-system root |
| P6E.cover | Feasibility of the exact covering |
| P6E.lower | Global lower bound on the covering radius |
| P6E.rho6_eq | Equality of the optimal radius and the exact algebraic radius |
| P6E.isLeast | Least feasible covering radius |
| P6E.finite_lt | Strict finite-demand non-attainment |
| P6E.plane_eq | Exact optimality with unrestricted centers |
| P6E.isLeastPlane | Least feasible radius with unrestricted centers |
| P6E.plane_finite_lt | Finite non-attainment with unrestricted centers |
| P6E.bridge | Polynomial root characterization and isolation |
| P6E.locRt2 | Global localization of sufficiently good coverings |
| P6M.p6_finite_nonattainment | Standalone finite non-attainment theorem |

The formal theorem statements and definitions are also available
in the [elaborated statement printout](Research/ExactOptimalityP6/deliverables/stmt_print.txt).

## 4. Axiom policy

The principal theorems depend only on the standard Lean axioms:

- propext
- Classical.choice
- Quot.sound

The authoritative final proofs contain no admitted proof
obligations and use no additional axioms or native_decide.

Large computational certificates are checked by the Lean kernel.
Their generators are not part of the mathematical trust base.

## 5. Proof methodology

The proof combines:

- Global geometric localization using exact branch-and-bound.
- A localization certificate containing 452,646 instructions
  distributed across 972 segments.
- Exact rational interval arithmetic.
- Existence and uniqueness of a root of a polynomial system.
- Equilibrium stress and moving geometric witnesses.
- Exact verification of the covering geometry.
- A global lower bound without symmetry assumptions on competitors.
- Strict improvement for every finite demand subset.
- A polynomial bridge establishing the exact algebraic radius.

The proof does not claim uniqueness of the optimal facility
configuration.

## 6. Algebraic characterization

The optimal radius R6 satisfies

    m52(R6) = 0,

where

    m52(r) = mS(r^2)

and mS is an integer polynomial of degree 26.

The exact coefficients are provided in:

[Polynomial coefficients](Research/ExactOptimalityP6/deliverables/mS_coefficients.txt)

Lean verifies the root characterization and uniqueness within
the stated rational isolating interval.

Irreducibility over the rationals was checked computationally
using SymPy. Irreducibility, and consequently the minimality
of the degree-52 polynomial, is not formally established
by the supplied Lean theorem.

## 7. Computational transparency

The original source components, certificate data, assembly
scripts and computational generators are included for inspection.

Both authoritative Lean proof files have been reconstructed
byte for byte from their retained assembly inputs, and their
original SHA-256 hashes have been confirmed.

Regeneration of every computational certificate from scratch
is not necessary for independent formal verification.

Some original generators retain working-directory assumptions
from their development environment. Complete standalone
regeneration of all computational certificates has not been
tested.

Optional Python dependencies are recorded in requirements.txt.
They are not needed for Lean verification.

## 8. Dependency versions

- Lean: 4.37.0-rc1
- Lean commit: 0b77e12952ad39077d80d8bd6b66d601f225c321
- Lake: 5.0.0
- Mathlib: v4.37.0-rc1
- Mathlib commit: 31ce06eaadf4a200c0e1407c5f10953cf606b8f8

The pinned Mathlib commit above was confirmed against both
the dependency manifest and the installed original dependency.

The optional computational generator environment used
Python 3.11.11.

## 9. Source integrity

From the repository root:

```bash
sha256sum -c Research/ExactOptimalityP6/deliverables/source_manifest.sha256
```

The authoritative proof hashes are:

```text
cb885830f81a61abd734495128cd5b86f94c8eaa9beadf567c8b6d07f290df54  Research/ExactOptimalityP6/P6EMain.lean
bcab0641373eec989381ca4237682dc8023cb0a05d27d6723964f04629ebd012  Research/NonAttainmentP6/P6Main.lean
```

The historical 39-entry source manifest is preserved under
provenance/ for archival comparison. Eight entries refer to
intentionally omitted development materials.

The current source manifest contains the 31 retained original
entries and is the appropriate manifest for verification.

## 10. Supporting documentation

- [Exact optimality research report](Research/ExactOptimalityP6/REPORT.md)
- [Finite non-attainment research report](Research/NonAttainmentP6/REPORT.md)
- [Original mathematical specification](Research/ExactOptimalityP6/handoff/SPEC.md)
- [Finite non-attainment mathematical writeup](Research/NonAttainmentP6/writeup/p6_nonattainment_statement.tex)
- [Exact optimality verification records](Research/ExactOptimalityP6/verification/)
- [Finite non-attainment verification records](Research/NonAttainmentP6/verification/)
- [References](REFERENCES.md)

Published literature is referenced by DOI or institutional
publication links rather than redistributed.

Historical reports may refer to original research infrastructure,
development files and checkpoints that are intentionally omitted
from this curated repository. These are not required for
verification of the authoritative Lean proofs.

## 11. Verification status and provenance

Original complete Lean verification: PASS.
Original theorem axiom audit: PASS.
Original independent raw axiom audit: PASS.
Source integrity verification: PASS.
Byte-for-byte proof reconstruction: PASS.

The standalone repository preserves the verified mathematical
sources without modification.

The baseline repository passed the reported clean-room compilation from a downloaded GitHub archive. Independent mathematical research review remains separate.

Original source snapshot:
0161d55822d10ecc7f3d5608e99e9ffb0c92e65b

Final exact optimality verification date: December 7, 2026.

## 12. Repository scope

This repository is intended as a reproducibility supplement
for academic research. It contains the final mathematical
proofs and relevant computational materials rather than a
complete chronological archive of the research process.

Obsolete proof versions, failed verification runs, development
checkpoints, operational journals and historical handoff
archives have been excluded.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.
