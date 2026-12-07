/-!
# Geometric helpers for the near-field theorem (reused)

Reused verbatim from `Research/ExactOptimalityP8/parts/G_nf.lean` (lines 20–131; there itself reused from
`Research/ExactOptimalityP9/parts/D_geom.lean` and `G_nf.lean`), with the point type `PC.Pt` replaced by
`P6R.RealPoint` and the squared distance `PC.sqd` replaced by `P6R.sqDist` (identical definitions:
`(x.1 - y.1)^2 + (x.2 - y.2)^2`).  `owner_le` is restated for six centers and the covering form of `P6R`
(`∀ x, inUnitSquare x → ∃ i, sqDist x (G i) ≤ r ^ 2`).
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

/-! ## Orientation and circumcenters (reused from P9 `D_geom.lean`) -/

/-- Twice the signed area of the triangle `(a, b, c)`. -/
def orient (a b c : RealPoint) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Circumcenter of `p q r` (meaningful when `orient p q r ≠ 0`). -/
def cD (p q r : RealPoint) : ℝ := 2 * ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1))
def cA (p q : RealPoint) : ℝ := (q.1 ^ 2 + q.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)
def cNx (p q r : RealPoint) : ℝ := cA p q * (r.2 - p.2) - cA p r * (q.2 - p.2)
def cNy (p q r : RealPoint) : ℝ := (q.1 - p.1) * cA p r - (r.1 - p.1) * cA p q
noncomputable def circ (p q r : RealPoint) : RealPoint := (cNx p q r * (cD p q r)⁻¹, cNy p q r * (cD p q r)⁻¹)

lemma circ_lin (p q r : RealPoint) (h : orient p q r ≠ 0) :
    2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) = cA p q ∧
    2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) = cA p r := by
  have hD : cD p q r ≠ 0 := by
    unfold cD; unfold orient at h; intro h0; apply h; linarith
  have k1 : 2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r) = cA p q * cD p q r := by
    unfold cNx cNy cD; ring
  have k2 : 2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r) = cA p r * cD p q r := by
    unfold cNx cNy cD; ring
  simp only [circ]
  constructor
  · calc 2 * ((q.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (q.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((q.1 - p.1) * cNx p q r + (q.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p q := by rw [k1, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  · calc 2 * ((r.1 - p.1) * (cNx p q r * (cD p q r)⁻¹) + (r.2 - p.2) * (cNy p q r * (cD p q r)⁻¹))
        = (2 * ((r.1 - p.1) * cNx p q r + (r.2 - p.2) * cNy p q r)) * (cD p q r)⁻¹ := by ring
      _ = cA p r := by rw [k2, mul_assoc, mul_inv_cancel₀ hD, mul_one]

lemma circ_eq_q (p q r : RealPoint) (h : orient p q r ≠ 0) : sqDist (circ p q r) p = sqDist (circ p q r) q := by
  have h1 := (circ_lin p q r h).1
  have e : sqDist (circ p q r) p - sqDist (circ p q r) q
      = -cA p q + 2 * ((q.1 - p.1) * (circ p q r).1 + (q.2 - p.2) * (circ p q r).2) := by
    unfold sqDist cA; ring
  linarith

lemma circ_eq_r (p q r : RealPoint) (h : orient p q r ≠ 0) : sqDist (circ p q r) p = sqDist (circ p q r) r := by
  have h1 := (circ_lin p q r h).2
  have e : sqDist (circ p q r) p - sqDist (circ p q r) r
      = -cA p r + 2 * ((r.1 - p.1) * (circ p q r).1 + (r.2 - p.2) * (circ p q r).2) := by
    unfold sqDist cA; ring
  linarith

/-! ## Tie points on the sides (reused from P9 `G_nf.lean`) -/

def eDx (p q : RealPoint) : ℝ := 2 * (q.2 - p.2)
def eNx (p q : RealPoint) (X : ℝ) : ℝ := ((q.1 - X) ^ 2 + q.2 ^ 2) - ((p.1 - X) ^ 2 + p.2 ^ 2)
/-- Point of the side `x = X` equidistant from `p` and `q`. -/
noncomputable def sideX (p q : RealPoint) (X : ℝ) : RealPoint := (X, eNx p q X * (eDx p q)⁻¹)
def eDy (p q : RealPoint) : ℝ := 2 * (q.1 - p.1)
def eNy (p q : RealPoint) (Y : ℝ) : ℝ := ((q.2 - Y) ^ 2 + q.1 ^ 2) - ((p.2 - Y) ^ 2 + p.1 ^ 2)
/-- Point of the side `y = Y` equidistant from `p` and `q`. -/
noncomputable def sideY (p q : RealPoint) (Y : ℝ) : RealPoint := (eNy p q Y * (eDy p q)⁻¹, Y)

lemma sideX_2 (p q : RealPoint) (X : ℝ) (h : eDx p q ≠ 0) : (sideX p q X).2 * eDx p q = eNx p q X := by
  simp only [sideX]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideY_1 (p q : RealPoint) (Y : ℝ) (h : eDy p q ≠ 0) : (sideY p q Y).1 * eDy p q = eNy p q Y := by
  simp only [sideY]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideX_eq (p q : RealPoint) (X : ℝ) (h : eDx p q ≠ 0) : sqDist (sideX p q X) p = sqDist (sideX p q X) q := by
  have h2 := sideX_2 p q X h
  have e1 : (sideX p q X).1 = X := rfl
  unfold sqDist; rw [e1]; unfold eDx eNx at h2
  linear_combination h2

lemma sideY_eq (p q : RealPoint) (Y : ℝ) (h : eDy p q ≠ 0) : sqDist (sideY p q Y) p = sqDist (sideY p q Y) q := by
  have h1 := sideY_1 p q Y h
  have e2 : (sideY p q Y).2 = Y := rfl
  unfold sqDist; rw [e2]; unfold eDy eNy at h1
  linear_combination h1

lemma circ_1 (p q r : RealPoint) (h : cD p q r ≠ 0) : (circ p q r).1 * cD p q r = cNx p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma circ_2 (p q r : RealPoint) (h : cD p q r ≠ 0) : (circ p q r).2 * cD p q r = cNy p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma orient_ne (p q r : RealPoint) (h : cD p q r ≠ 0) : orient p q r ≠ 0 := by
  intro h0; apply h; unfold cD; unfold orient at h0; linarith

/-! ## Distance comparison through the polynomial `phiL` (reused from P9 `G_nf.lean`) -/

def phiL (D Nx Ny : ℝ) (p l : RealPoint) : ℝ :=
  D * ((l.1 ^ 2 + l.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)) - 2 * (Nx * (l.1 - p.1) + Ny * (l.2 - p.2))

lemma far_of (w p l : RealPoint) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny) :
    D * (sqDist w l - sqDist w p) = phiL D Nx Ny p l := by
  unfold sqDist phiL
  linear_combination (-2 * (l.1 - p.1)) * h1 + (-2 * (l.2 - p.2)) * h2

lemma le_of_phi (w p l : RealPoint) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < D) (hP : 0 < phiL D Nx Ny p l) : sqDist w p ≤ sqDist w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma le_of_phi' (w p l : RealPoint) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < -D) (hP : 0 < -phiL D Nx Ny p l) : sqDist w p ≤ sqDist w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma inQ_of (v D N : ℝ) (hv : v * D = N) (hD : 0 < D) (h0 : 0 < N) (h1 : 0 < D - N) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma inQ_of' (v D N : ℝ) (hv : v * D = N) (hD : 0 < -D) (h0 : 0 < -N) (h1 : 0 < -(D - N)) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma owner_le {G : Fin 6 → RealPoint} {r : ℝ}
    (hc : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) (w : RealPoint)
    (hw : inUnitSquare w) (o : Fin 6) (hmin : ∀ k, sqDist w (G o) ≤ sqDist w (G k)) : sqDist w (G o) ≤ r ^ 2 := by
  obtain ⟨k, hk⟩ := hc w hw
  exact (hmin k).trans hk

end P6E
