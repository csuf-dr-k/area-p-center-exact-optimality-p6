# Build Research/NonAttainmentP6/P6Main.lean from the project sources, a generated certificate and the assembly.
import sys
from pathlib import Path
D = str(Path(__file__).resolve().parent.parent) + '/'
cert=sys.argv[1]; asm=sys.argv[2]; out=sys.argv[3]
def body(p):
    s=open(p).read().replace('import Mathlib\n','',1)
    return '\n'.join(l for l in s.split('\n') if not l.startswith('#print axioms'))
R=body(D+'P6Robust.lean'); L=body(D+'P6Local.lean'); X=body(D+'P6Loc.lean')
a=L.index('/-! ## The competitor exclusion certificate'); b=L.index('end P6L')
L=L[:a]+L[b:]
C=open(cert).read()
X=X.replace('\nend P6X', '\n'+C+'\nend P6X')
A=open(asm).read()
final=r'''
namespace P6M

/-- MAIN THEOREM (p = 6, closed unit square, closed disks, centers in the square).
    For every finite set V of points of the square, the minimal covering
    radius of V by six disks is strictly smaller than that of the whole square:
    the area optimum R₆* = ρ₆(Q) is never attained by a finite demand set. -/
theorem p6_finite_nonattainment :
    ∀ V : Set P6R.RealPoint, V.Finite → V ⊆ P6R.unitSquare →
      P6R.rho6 V < P6R.rho6 P6R.unitSquare :=
  p6_nonattain_of_glob (P6X.glob_good LocGoal (globAcc_good LocGoal (fun _ h => h)))

end P6M

#print axioms P6X.runG_sound
#print axioms P6X.glob_good
#print axioms P6M.acc_good
#print axioms P6M.locAt_of_glob
#print axioms P6M.p6_finite_nonattainment
'''
hdr='''import Mathlib

/-!
# P6Main: finite non-attainment for six disks covering the unit square

Single-file assembly (no imports beyond Mathlib):
* `P6R` — robust improvability near Melissen--Schuur, existence of an optimum,
  symmetry, the reduction `p6_nonattain_of_loc`, explicit covers (P6Robust.lean);
* `P6L` — Lagrangian local certificate and `ms_local_loc` (P6Local.lean);
* `P6X` — localization engine (P6Loc.lean) and the generated global
  localization certificate at Rt2 = 0.298727065;
* `P6M` — assembly and the main theorem `P6M.p6_finite_nonattainment`.

Generated certificate data is untrusted; every certificate is re-checked by the
Lean kernel (`decide +kernel`).  No `sorry`, `admit`, `axiom` or `native_decide`.
-/
'''
open(out,'w').write(hdr+R+'\n'+L+'\n'+X+'\n'+A+'\n'+final)
print('written',out,len(open(out).read()))
