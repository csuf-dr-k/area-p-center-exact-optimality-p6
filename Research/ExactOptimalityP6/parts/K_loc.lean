/-!
# E1: the localization theorem of the p = 6 project, exported

`P6M.locAt_of_glob` applied to the kernel-checked global localization certificate (`P6X.glob_good`, `P6M.globAcc_good`;
452,646 instructions in 972 segments, unchanged from checkpoint S0011 of `Research/NonAttainmentP6`): every
square-feasible six-disk covering of the closed unit square with radius `r ≤ Rt2 = 0.298727065` is, after a symmetry
of the square and a relabeling, inside the robust boxes `P6R.msBox` (half-width `1/2000` around `P6R.msCenter`).
This is exactly the term used in `P6M.p6_finite_nonattainment` (P6Main.lean).
-/

namespace P6E

theorem locRt2 : P6R.LocAt ((P6R.Rt2 : ℚ) : ℝ) :=
  P6M.locAt_of_glob (P6X.glob_good P6M.LocGoal (P6M.globAcc_good P6M.LocGoal (fun _ h => h)))

end P6E
