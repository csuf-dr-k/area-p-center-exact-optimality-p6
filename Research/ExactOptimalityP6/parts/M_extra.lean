/-!
# Remaining E6/E1 statements

`isLeastPlane`: `R6` is the least covering radius with centers anywhere in the plane (SPEC E6, by
`coverRadiiPlane_eq`).  `encl`: the E1 enclosure `0.29872706223690 ≤ ρ₆(Q) ≤ Rt2`, from the exact value.
-/

namespace P6E

/-- **E6, unrestricted centers.**  `R6` is the least radius of six closed disks with centers anywhere in the
plane covering the closed unit square. -/
theorem isLeastPlane : IsLeast (coverRadiiPlane P6R.unitSquare) R6 := by
  rw [coverRadiiPlane_eq P6R.unitSquare subset_rfl]
  exact isLeast

/-- **E1 export.**  The certified enclosure of `ρ₆(Q)` by the localization radius `Rt2 = 0.298727065`. -/
theorem encl : (29872706223690 / 10 ^ 14 : ℝ) ≤ P6R.rho6 P6R.unitSquare ∧
    P6R.rho6 P6R.unitSquare ≤ ((P6R.Rt2 : ℚ) : ℝ) := by
  rw [rho6_eq]
  exact ⟨by linarith [R6_bd.1], R6_lt_Rt2.le⟩

end P6E
