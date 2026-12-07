/-!
# Plane-geometry helpers for the exact covering (reused)

Reused verbatim from `Research/QinghuaExactOptimality/parts/Core.lean.part` (lines 56–240: `sqd_nonneg`,
`orient_swap`, `orient_cyc`, `orient_sq_le`, `sqd_pos_of_orient`, `bary1`, `bary2`, `bary_sum`, `tri_identity`,
`tri`, `fanP`, `fan`, `edge_of_con`), with `QH.Pt` replaced by `P6R.RealPoint` and `QH.sqd` by `P6R.sqDist`
(identical definitions).  The definition of `orient` (QH lines 58–59) and the QH section header at line 241 is omitted: the identical `orient` of
`F_geom.lean` is used.
-/

namespace P6E

open P6R (RealPoint sqDist inUnitSquare)

lemma sqd_nonneg (u v : RealPoint) : 0 ≤ sqDist u v := by unfold sqDist; positivity


lemma orient_swap (a b c : RealPoint) : orient a b c = - orient b a c := by unfold orient; ring

lemma orient_cyc (a b c : RealPoint) : orient a b c = orient b c a := by unfold orient; ring

/-- `orient² ≤ |b-a|² |c-a|²` (2-D Lagrange identity). -/
lemma orient_sq_le (a b c : RealPoint) : orient a b c ^ 2 ≤ sqDist a b * sqDist c a := by
  have h : sqDist a b * sqDist c a = orient a b c ^ 2
      + ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) ^ 2 := by
    unfold sqDist orient; ring
  rw [h]; nlinarith [sq_nonneg ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2))]

lemma sqd_pos_of_orient (a b c : RealPoint) (h : 0 < orient a b c) : 0 < sqDist a b := by
  have h1 := orient_sq_le a b c
  have h2 : 0 < orient a b c ^ 2 := by positivity
  have h3 := sqd_nonneg a b
  have h4 := sqd_nonneg c a
  rcases h3.lt_or_eq with h5 | h5
  · exact h5
  · rw [← h5] at h1; nlinarith

/-- Barycentric (Cramer) identities. -/
lemma bary1 (a b c x : RealPoint) :
    orient a b c * x.1 = orient b c x * a.1 + orient c a x * b.1 + orient a b x * c.1 := by
  unfold orient; ring

lemma bary2 (a b c x : RealPoint) :
    orient a b c * x.2 = orient b c x * a.2 + orient c a x * b.2 + orient a b x * c.2 := by
  unfold orient; ring

lemma bary_sum (a b c x : RealPoint) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  unfold orient; ring

/-- The barycentric identity for the squared distance. -/
lemma tri_identity (a b c x f : RealPoint) (ρ : ℝ) :
    orient a b c ^ 2 * (ρ - sqDist x f) =
      orient a b c * (orient b c x * (ρ - sqDist a f) + orient c a x * (ρ - sqDist b f)
        + orient a b x * (ρ - sqDist c f))
      + (orient b c x * orient c a x * sqDist a b + orient c a x * orient a b x * sqDist b c
        + orient a b x * orient b c x * sqDist c a) := by
  unfold orient sqDist; ring

/-- A point of a positively oriented triangle whose vertices lie in the closed disk
`sqDist · f ≤ ρ` lies in the disk, and reaches its boundary only at a vertex. -/
lemma tri (a b c x f : RealPoint) (ρ : ℝ) (hD : 0 < orient a b c)
    (h1 : 0 ≤ orient a b x) (h2 : 0 ≤ orient b c x) (h3 : 0 ≤ orient c a x)
    (ha : sqDist a f ≤ ρ) (hb : sqDist b f ≤ ρ) (hc : sqDist c f ≤ ρ) :
    sqDist x f ≤ ρ ∧ (sqDist x f = ρ → x = a ∨ x = b ∨ x = c) := by
  have hid := tri_identity a b c x f ρ
  have hsum := bary_sum a b c x
  have hx1 := bary1 a b c x
  have hx2 := bary2 a b c x
  have dab : 0 < sqDist a b := sqd_pos_of_orient a b c hD
  have dbc : 0 < sqDist b c := sqd_pos_of_orient b c a (by rw [← orient_cyc]; exact hD)
  have dca : 0 < sqDist c a := sqd_pos_of_orient c a b (by rw [← orient_cyc, ← orient_cyc]; exact hD)
  set D := orient a b c with hDdef
  set α := orient b c x
  set β := orient c a x
  set γ := orient a b x
  have e1 : 0 ≤ α * (ρ - sqDist a f) := mul_nonneg h2 (by linarith)
  have e2 : 0 ≤ β * (ρ - sqDist b f) := mul_nonneg h3 (by linarith)
  have e3 : 0 ≤ γ * (ρ - sqDist c f) := mul_nonneg h1 (by linarith)
  have t1 : 0 ≤ D * (α * (ρ - sqDist a f) + β * (ρ - sqDist b f) + γ * (ρ - sqDist c f)) :=
    mul_nonneg hD.le (by linarith)
  have p1 : 0 ≤ α * β * sqDist a b := mul_nonneg (mul_nonneg h2 h3) dab.le
  have p2 : 0 ≤ β * γ * sqDist b c := mul_nonneg (mul_nonneg h3 h1) dbc.le
  have p3 : 0 ≤ γ * α * sqDist c a := mul_nonneg (mul_nonneg h1 h2) dca.le
  have hD2 : 0 < D ^ 2 := by positivity
  constructor
  · by_contra hneg
    rw [not_le] at hneg
    have : D ^ 2 * (ρ - sqDist x f) < 0 := mul_neg_of_pos_of_neg hD2 (by linarith)
    linarith
  · intro heq
    have h0 : D ^ 2 * (ρ - sqDist x f) = 0 := by rw [heq]; ring
    have q1 : α * β * sqDist a b = 0 := by linarith
    have q2 : β * γ * sqDist b c = 0 := by linarith
    have q3 : γ * α * sqDist c a = 0 := by linarith
    have r1 : α * β = 0 := (mul_eq_zero.mp q1).resolve_right dab.ne'
    have r2 : β * γ = 0 := (mul_eq_zero.mp q2).resolve_right dbc.ne'
    have r3 : γ * α = 0 := (mul_eq_zero.mp q3).resolve_right dca.ne'
    have hDne : D ≠ 0 := hD.ne'
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · -- γ = D, x = c
        have hγ : γ = D := by linarith
        right; right
        apply Prod.ext
        · apply mul_left_cancel₀ hDne
          rw [hx1, hα, hβ, hγ]; ring
        · apply mul_left_cancel₀ hDne
          rw [hx2, hα, hβ, hγ]; ring
      · have hγ : γ = 0 := (mul_eq_zero.mp r2).resolve_left hβ
        have hβD : β = D := by linarith
        right; left
        apply Prod.ext
        · apply mul_left_cancel₀ hDne
          rw [hx1, hα, hβD, hγ]; ring
        · apply mul_left_cancel₀ hDne
          rw [hx2, hα, hβD, hγ]; ring
    · have hβ : β = 0 := (mul_eq_zero.mp r1).resolve_left hα
      have hγ : γ = 0 := (mul_eq_zero.mp r3).resolve_right hα
      have hαD : α = D := by linarith
      left
      apply Prod.ext
      · apply mul_left_cancel₀ hDne
        rw [hx1, hαD, hβ, hγ]; ring
      · apply mul_left_cancel₀ hDne
        rw [hx2, hαD, hβ, hγ]; ring

/-- Fan condition for `x` w.r.t. the polygon `w0, b, L...`: positive fan triangles,
`x` left of every edge from `b` on, including the closing edge back to `w0`. -/
def fanP (w0 x : RealPoint) : RealPoint → List RealPoint → Prop
  | b, [] => 0 ≤ orient b w0 x
  | b, v :: L => 0 < orient w0 b v ∧ 0 ≤ orient b v x ∧ fanP w0 x v L

/-- Fan lemma (discrete intermediate value argument over fan triangles). -/
lemma fan (w0 x f : RealPoint) (ρ : ℝ) (h0 : sqDist w0 f ≤ ρ) :
    ∀ (L : List RealPoint) (b v : RealPoint), 0 ≤ orient w0 b x → fanP w0 x b (v :: L) →
      sqDist b f ≤ ρ → (∀ u ∈ v :: L, sqDist u f ≤ ρ) →
      sqDist x f ≤ ρ ∧ (sqDist x f = ρ → x = w0 ∨ x = b ∨ x ∈ v :: L) := by
  intro L
  induction L with
  | nil =>
    intro b v hb hfan hbd hv
    simp only [fanP] at hfan
    obtain ⟨hpos, hbv, hclose⟩ := hfan
    have h := tri w0 b v x f ρ hpos hb hbv hclose h0 hbd (hv v (by simp))
    refine ⟨h.1, fun he => ?_⟩
    rcases h.2 he with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by simp [h']))
  | cons v' L ih =>
    intro b v hb hfan hbd hv
    simp only [fanP] at hfan
    obtain ⟨hpos, hbv, hrest⟩ := hfan
    by_cases hc : 0 ≤ orient v w0 x
    · have h := tri w0 b v x f ρ hpos hb hbv hc h0 hbd (hv v (by simp))
      refine ⟨h.1, fun he => ?_⟩
      rcases h.2 he with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by simp [h']))
    · have hv0 : 0 ≤ orient w0 v x := by rw [orient_swap]; linarith
      have h := ih v v' hv0 hrest (hv v (by simp)) (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      refine ⟨h.1, fun he => ?_⟩
      rcases h.2 he with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (by simp [h']))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h'))

/-- An edge `a → b` on the zero line of a linear form `ℓ(x) = g·x + h`, with outward
normal anti-parallel to `g`: `ℓ(x) ≥ 0` puts `x` left of the edge. -/
lemma edge_of_con (a b x g : RealPoint) (h : ℝ)
    (hon : g.1 * a.1 + g.2 * a.2 + h = 0)
    (hpar : (-(b.2 - a.2)) * g.2 - (b.1 - a.1) * g.1 = 0)
    (hdot : 0 < (-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2)
    (hx : 0 ≤ g.1 * x.1 + g.2 * x.2 + h) :
    0 ≤ orient a b x := by
  have key : (g.1 ^ 2 + g.2 ^ 2) * orient a b x
      = ((-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2) * (g.1 * x.1 + g.2 * x.2 + h) := by
    have hh : h = -(g.1 * a.1 + g.2 * a.2) := by linarith
    rw [hh]
    unfold orient
    linear_combination (-(g.1 * (x.2 - a.2) - g.2 * (x.1 - a.1))) * hpar
  have hg : 0 < g.1 ^ 2 + g.2 ^ 2 := by
    by_contra hneg
    rw [not_lt] at hneg
    have hg1 : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    have hg2 : g.2 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    rw [hg1, hg2] at hdot
    simp at hdot
  by_contra hneg
  rw [not_le] at hneg
  have : (g.1 ^ 2 + g.2 ^ 2) * orient a b x < 0 := mul_neg_of_pos_of_neg hg hneg
  have : 0 ≤ ((-(b.2 - a.2)) * g.1 + (b.1 - a.1) * g.2) * (g.1 * x.1 + g.2 * x.2 + h) :=
    mul_nonneg hdot.le hx
  linarith


end P6E
