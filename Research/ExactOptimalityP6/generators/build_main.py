#!/usr/bin/env python3
"""Build the final single-file assembly P6EMain.lean (own code, 2026-12-07).

P6EMain.lean = Research/NonAttainmentP6/P6Main.lean VERBATIM (sha256 checked against checkpoint S0011 of
NonAttainmentP6) followed by the new parts of this project (no development stub).  A single file is used because
importing P6Main as a module would need a new `lean_lib` stanza in lakefile.toml, which requires the user's approval.

usage: build_main.py
"""
import hashlib
from pathlib import Path

P6MAIN_SHA = 'bcab0641373eec989381ca4237682dc8023cb0a05d27d6723964f04629ebd012'
PARTS = ['parts/A_defs.lean', 'parts/B_iv.lean', 'parts/C_rootdata.lean', 'parts/C_root.lean', 'parts/D_root.lean',
         'parts/E_stress.lean', 'parts/F_geom.lean', 'parts/G_nf.lean', 'parts/H_fan.lean', 'parts/I_cover.lean',
         'parts/K_loc.lean', 'parts/J_main.lean', 'parts/J_bridge.lean', 'parts/M_extra.lean', 'parts/L_final.lean']

def main():
    proj = Path(__file__).resolve().parent.parent
    main_src = (proj.parent / 'NonAttainmentP6' / 'P6Main.lean').read_bytes()
    h = hashlib.sha256(main_src).hexdigest()
    if h != P6MAIN_SHA:
        raise SystemExit('P6Main.lean hash mismatch: %s' % h)
    chunks = [main_src.decode()]
    if not chunks[0].endswith('\n'): chunks.append('\n')
    chunks.append('\n/-! ===== end of the verbatim copy of `Research/NonAttainmentP6/P6Main.lean` (sha256 %s) ===== -/\n'
                  % P6MAIN_SHA)
    for p in PARTS:
        src = (proj / p).read_text()
        if any(l.startswith('import ') for l in src.splitlines()):
            raise SystemExit(f'part {p} must not contain import lines')
        if 'sorry' in src.replace('`sorry`', '') or 'admit' in src.split() or 'native_decide' in src.replace('`native_decide`', ''):
            raise SystemExit(f'part {p} contains a forbidden token')
        hp = hashlib.sha256(src.encode()).hexdigest()[:16]
        chunks.append(f"\n/-! ===== part `ExactOptimalityP6/{p}` (sha256 {hp}...) ===== -/\n\n")
        chunks.append(src)
    out = proj / 'P6EMain.lean'
    out.write_text(''.join(chunks))
    print('wrote', out.name, sum(len(c.encode()) for c in chunks), 'bytes')

if __name__ == '__main__':
    main()
