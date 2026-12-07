/-!
# Final theorem (all E6 claims in one statement, no `Classical.choose` in the statement)

The polynomial system `sys` (`f1 = f2 = f3 = f4 = g0 = 0`, `A_defs.lean`) has exactly one zero `x` in the box `Bx`
(half-width `10⁻⁴⁰` around a rational 50-digit point).  Its last coordinate `x 4` is:
the exact optimal covering radius `ρ₆(Q)` of the closed unit square by six closed disks with centers in the square
(as an infimum, and as the least covering radius); strictly larger than `ρ₆(V)` for every finite `V ⊆ Q`; equal to
the optimal radius with centers anywhere in the plane (as an infimum and as the least radius), again strictly
larger than every finite-subset radius; `0.2987270622369191 ≤ x 4 ≤ 0.2987270622369192`; and a root of the
explicit degree-52 integer polynomial `m52 r = mS (r ^ 2)` (`J_bridge.lean`), its only root in that interval.
Also exported: the localization `P6R.LocAt Rt2` of the original project (E1).  The exact optimal configuration is
`Fs` (`I_cover.lean`), inside the robust boxes `P6R.msBox` (`Fs_box`).
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

theorem final : ∃ x : Fin 5 → ℝ, (x ∈ Bx ∧ sys x = 0) ∧ (∀ y : Fin 5 → ℝ, y ∈ Bx ∧ sys y = 0 → y = x) ∧
    P6R.rho6 P6R.unitSquare = x 4 ∧ IsLeast (P6R.coverRadii P6R.unitSquare) (x 4) ∧ P6R.OptimalAt (x 4) ∧
    (∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → P6R.rho6 V < x 4) ∧
    rho6Plane P6R.unitSquare = x 4 ∧ IsLeast (coverRadiiPlane P6R.unitSquare) (x 4) ∧
    (∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → rho6Plane V < x 4) ∧
    (2987270622369191 / 10 ^ 16 : ℝ) ≤ x 4 ∧ x 4 ≤ (2987270622369192 / 10 ^ 16 : ℝ) ∧
    mS (x 4 ^ 2) = 0 ∧ m52 (x 4) = 0 ∧
    (∀ r : ℝ, (2987270622369191 / 10 ^ 16 : ℝ) ≤ r → r ≤ (2987270622369192 / 10 ^ 16 : ℝ) →
      m52 r = 0 → r = x 4) ∧
    P6R.LocAt ((P6R.Rt2 : ℚ) : ℝ) :=
  ⟨xs, xs_spec, fun _ hy => C0.unique hy xs_spec, rho6_eq, isLeast, optimalAt, finite_lt, plane_eq,
    isLeastPlane, plane_finite_lt, R6_bd.1, R6_bd.2, bridge.1, bridge.2.1, bridge.2.2.2, locRt2⟩

end P6E

#print axioms P6E.final
#print axioms P6E.headline
#print axioms P6E.rho6_eq
#print axioms P6E.finite_lt
#print axioms P6E.isLeast
#print axioms P6E.optimalAt
#print axioms P6E.plane_eq
#print axioms P6E.isLeastPlane
#print axioms P6E.plane_finite_lt
#print axioms P6E.lowerPlane
#print axioms P6E.rho6_bounds
#print axioms P6E.encl
#print axioms P6E.bridge
#print axioms P6E.Fs_box
#print axioms P6E.locRt2
#print axioms P6E.lower
#print axioms P6E.NF
#print axioms P6E.S1
#print axioms P6E.cover
#print axioms P6E.C0
