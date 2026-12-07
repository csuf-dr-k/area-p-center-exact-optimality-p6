# Generators (untrusted; every output is re-checked by Lean's kernel)

These are my own scripts, written in this project; they are not handoff code. Their outputs are untrusted: every certificate is re-checked exactly in Python and then by Lean's kernel.

## Scripts

| Script | Purpose |
|---|---|
| `genlb2.cpp` | Exclusion B&B certificate generator. Build with `g++ -O2 -std=c++17 -o genlb2 genlb2.cpp`. Usage: `./genlb2 Ln Ld out.txt [threshold]` |
| `segment.py` | Exact re-check, segmentation (≤ 8,000 instructions per segment), `Nat` packing, and Lean emission. Usage: `python3 -I segment.py Ln Ld cert.txt name out.lean 8000` |
| `cert2lean.py` | Older unsegmented emitter. Superseded by `segment.py`. |
| `genlocal3.py`, `gencert2.py`, `emit.py` | Local Lagrangian certificate: witnesses → bounds/LDLᵀ → Lean `LocalCert`. Modes: `ms`, `comp`, `valley:<da>`. |
| `tightcover.py` | Tight explicit cover quadtree, Rt = 0.298727083. |
| `tree.py`, `gen.py` | Robust quadtree certificates used in `P6Robust` Part III. |
| `ms.py` | High-precision Melissen–Schuur configuration. |
| `lloyd.py`, `census.py` | Numerical landscape census. **Discovery only; not part of any proof.** |

## Data

`competitor.npy`: the refined competing local minimum, c = 0.2989514525.

## Requirements

The conda python3 environment with numpy, scipy, sympy and mpmath. Run with `python3 -I`.

## B5 localization pipeline (2026-11-25)

These scripts expect the scratchpad layout they were developed in (`prod/`, `lag/`, `b5/` side by side). Adjust the `sys.path` lines to run them from here.

| Script | Purpose |
|---|---|
| `exact.py` | Exact integer ports of the `P6Loc` checker primitives: witness, contraction, empty, anchor, region. |
| `lagleaf.py` | Exact port of the Lagrangian leaf checker `leafF`. Also does the contact enumeration and LP weight choice (HiGHS, centered and scaled objective). |
| `gen.py` | Global localization generator. Node-level hybrid: anchor, acceptance, witness, contraction, then Lagrangian leaf. Splitting cuts acceptance faces first, then uses one-step lookahead. Every emitted instruction is exactly verified. Usage: `python3 -I gen.py <frontier depth> <processes> out.pkl` |
| `emit3.py` | Re-checks the whole instruction tree exactly. Packs it into the `runP3` encoding and cuts subtrees into segments by weighted kernel cost (Lagrangian leaf = 1 + 6 × contacts). Emits the Lean certificate (`<name>_good`). Usage: `python3 -I emit3.py out.pkl glob cert.lean [8000]` |
| `laggen.py`, `emitG.py` | Lagrangian sub-search generator and emitter, used for local tests such as `msSub46`. |
| `assembly_dev.lean` | Assembly section (`P6M`): acceptance boxes, `LocAt`, final theorem. |
| `genloc.cpp` | Old-engine-only localization with deferral (superseded; kept for the record). |
| `b5/` | Float prototypes and landscape scripts (`land.py`, `images.py`, `lagbb2.py`, `lagglob.py`, `hyglob*.py`). **Discovery only, not part of any proof.** |
