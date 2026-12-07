/-!
# E5–E6: exact global optimum and finite non-attainment for six disks covering the unit square

* `lower`: every square-feasible covering at radius `r ≥ 0` has `R6 ≤ r` — for `r ≤ Rt2` by the localization theorem
  `locRt2` (after a symmetry and relabeling the centers are in the robust boxes) and the near-field theorem `NF`;
  for `r > Rt2` because `R6 < Rt2`.
* `optimalAt`: `P6R.OptimalAt R6` (the exact configuration `Fs` covers at `R6`, theorem `cover`).
* `rho6_eq`: `P6R.rho6 P6R.unitSquare = R6`;  `finite_lt`: `P6R.rho6 V < R6` for every finite `V` in the square.
* `headline`: the same statements without `Classical.choose`: the polynomial system `sys` has exactly one zero `x` in
  the box `Bx`, and `ρ₆(Q) = x 4`, `ρ₆(V) < x 4` for finite `V ⊆ Q`.
* Unrestricted plane: `rho6Plane` allows centers anywhere in `ℝ²`; clamping a center to the square does not increase
  its distance to any point of the square (`clamp_le`), so `rho6Plane V = P6R.rho6 V` for `V ⊆ Q`
  (`rho6Plane_eq`), giving `plane_eq` and `plane_finite_lt`.
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

/-- `R6` lies below the localization threshold `Rt2 = 0.298727065`. -/
lemma R6_lt_Rt2 : R6 < ((P6R.Rt2 : ℚ) : ℝ) := by
  have h := R6_bd.2
  have e : ((P6R.Rt2 : ℚ) : ℝ) = 298727065 / 1000000000 := by
    unfold P6R.Rt2
    push_cast
    ring
  rw [e]
  linarith

/-- **Lower bound (E5).**  Every covering of the closed unit square by six closed disks of radius `r ≥ 0` with
centers in the square has `R6 ≤ r`. -/
theorem lower (G : Fin 6 → RealPoint) (hG : ∀ i, inUnitSquare (G i)) (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) : R6 ≤ r := by
  by_cases hrt : r ≤ ((P6R.Rt2 : ℚ) : ℝ)
  · obtain ⟨b, π, hb⟩ := locRt2 G hG r hr hrt hc
    exact NF (fun i => P6R.symm b (G (π i))) hb r hr (P6R.cover_transfer b π G r hc)
  · have h := R6_lt_Rt2
    push Not at hrt
    linarith

/-- `R6` is the exact continuous-area optimum in the sense of `P6R.OptimalAt`. -/
theorem optimalAt : P6R.OptimalAt R6 := ⟨⟨Fs, Fs_sq, cover⟩, lower⟩

/-- **Main theorem (E6).**  `ρ₆(Q) = R6`. -/
theorem rho6_eq : P6R.rho6 P6R.unitSquare = R6 := P6R.rho6_square_eq R6 R6_pos.le optimalAt

/-- `R6` is the least covering radius (the infimum is attained, by `Fs`). -/
theorem isLeast : IsLeast (P6R.coverRadii P6R.unitSquare) R6 := by
  refine ⟨⟨R6_pos.le, Fs, Fs_sq, fun x hx => cover x hx⟩, ?_⟩
  rintro s ⟨hs0, G, hGQ, hGc⟩
  exact lower G hGQ s hs0 (fun x hx => hGc x hx)

/-- **Finite non-attainment (E6).**  For every finite `V` in the closed unit square, `ρ₆(V) < R6`. -/
theorem finite_lt : ∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → P6R.rho6 V < R6 := by
  intro V hV hVQ
  rw [← rho6_eq]
  exact P6M.p6_finite_nonattainment V hV hVQ

/-- Certified enclosure: `0.2987270622369191 ≤ ρ₆(Q) ≤ 0.2987270622369192`. -/
theorem rho6_bounds : (2987270622369191 / 10 ^ 16 : ℝ) ≤ P6R.rho6 P6R.unitSquare ∧
    P6R.rho6 P6R.unitSquare ≤ (2987270622369192 / 10 ^ 16 : ℝ) := by
  rw [rho6_eq]
  exact R6_bd

/-- **Headline (no `Classical.choose` in the statement).**  The system `sys` (`f1 = f2 = f3 = f4 = g0 = 0`) has
exactly one zero `x` in the box `Bx`; its last coordinate is `ρ₆(Q)`, and `ρ₆(V) < ρ₆(Q)` for finite `V ⊆ Q`. -/
theorem headline : ∃ x : Fin 5 → ℝ, (x ∈ Bx ∧ sys x = 0) ∧
    (∀ y : Fin 5 → ℝ, y ∈ Bx ∧ sys y = 0 → y = x) ∧
    P6R.rho6 P6R.unitSquare = x 4 ∧
    ∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → P6R.rho6 V < x 4 :=
  ⟨xs, xs_spec, fun _ hy => C0.unique hy xs_spec, rho6_eq, finite_lt⟩

/-! ## Unrestricted-plane formulation -/

/-- Radii `s ≥ 0` at which six closed disks with centers ANYWHERE in the plane cover `V`. -/
def coverRadiiPlane (V : Set RealPoint) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, ∀ x ∈ V, ∃ i : Fin 6, sqDist x (G i) ≤ s ^ 2}

/-- The six-center covering radius with unrestricted centers. -/
noncomputable def rho6Plane (V : Set RealPoint) : ℝ := sInf (coverRadiiPlane V)

/-- Projection of a point onto the closed unit square. -/
noncomputable def clampPt (g : RealPoint) : RealPoint := (max 0 (min 1 g.1), max 0 (min 1 g.2))

lemma clamp1 (t g : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t - max 0 (min 1 g)) ^ 2 ≤ (t - g) ^ 2 := by
  rcases le_total g 0 with hg | hg
  · have e : max 0 (min 1 g) = 0 := by
      rw [min_eq_right (by linarith)]
      exact max_eq_left hg
    rw [e]
    nlinarith
  · rcases le_total g 1 with hg1 | hg1
    · have e : max 0 (min 1 g) = g := by
        rw [min_eq_right hg1]
        exact max_eq_right hg
      rw [e]
    · have e : max 0 (min 1 g) = 1 := by
        rw [min_eq_left hg1]
        exact max_eq_right zero_le_one
      rw [e]
      nlinarith

lemma clamp_sq (g : RealPoint) : inUnitSquare (clampPt g) :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Projecting a center onto the square does not increase its distance to any point of the square. -/
lemma clamp_le (x g : RealPoint) (hx : inUnitSquare x) : sqDist x (clampPt g) ≤ sqDist x g := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have a := clamp1 x.1 g.1 h1 h2
  have b := clamp1 x.2 g.2 h3 h4
  unfold sqDist clampPt
  linarith

theorem coverRadiiPlane_eq (V : Set RealPoint) (hV : V ⊆ P6R.unitSquare) :
    coverRadiiPlane V = P6R.coverRadii V := by
  ext s
  constructor
  · rintro ⟨hs, G, hG⟩
    refine ⟨hs, fun i => clampPt (G i), fun i => clamp_sq (G i), fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hG x hx
    exact ⟨i, (clamp_le x (G i) (hV hx)).trans hi⟩
  · rintro ⟨hs, G, -, hG⟩
    exact ⟨hs, G, hG⟩

/-- For demand sets in the square, the unrestricted-plane radius equals the square-feasible radius. -/
theorem rho6Plane_eq (V : Set RealPoint) (hV : V ⊆ P6R.unitSquare) : rho6Plane V = P6R.rho6 V := by
  unfold rho6Plane P6R.rho6
  rw [coverRadiiPlane_eq V hV]

/-- Lower bound with unrestricted centers. -/
theorem lowerPlane (G : Fin 6 → RealPoint) (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) : R6 ≤ r := by
  refine lower (fun i => clampPt (G i)) (fun i => clamp_sq (G i)) r hr (fun x hx => ?_)
  obtain ⟨i, hi⟩ := hc x hx
  exact ⟨i, (clamp_le x (G i) hx).trans hi⟩

/-- **Plane version of the main theorem.** -/
theorem plane_eq : rho6Plane P6R.unitSquare = R6 := by
  rw [rho6Plane_eq P6R.unitSquare subset_rfl]
  exact rho6_eq

/-- **Plane version of finite non-attainment.** -/
theorem plane_finite_lt : ∀ V : Set RealPoint, V.Finite → V ⊆ P6R.unitSquare → rho6Plane V < R6 := by
  intro V hV hVQ
  rw [rho6Plane_eq V hVQ]
  exact finite_lt V hV hVQ

/-- The optimal configuration lies in the robust boxes `P6R.msBox` (the Melissen–Schuur configuration). -/
theorem Fs_box : ∀ i, P6R.inRect (P6R.msBox i) (Fs i) := by
  obtain ⟨a1, a2⟩ := aS_bd
  obtain ⟨u1, u2⟩ := uS_bd
  obtain ⟨c1, c2⟩ := cS_bd
  obtain ⟨v1, v2⟩ := vS_bd
  intro i
  fin_cases i <;> simp only [P6R.inRect, P6R.msBox, P6R.msCenter, P6R.boxHalf, Fs, F0, F1, F2, F3, F4, F5] <;>
    norm_num <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end P6E
