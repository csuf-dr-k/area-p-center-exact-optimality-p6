import Mathlib

/-!
# P6Robust: robust critical-contact localization near the Melissen--Schuur
# six-circle covering, and conditional finite non-attainment for p = 6

Self-contained development (NonAttainmentP6, session 2026-11-24).

The basic definitions `RealPoint`, `sqDist`, `inUnitSquare`, `coordClose`
and the finite non-attainment predicate are copied verbatim (up to the
namespace) from the audited Version 28/29 development
(`PcenterP6Anchors.v28FiniteNonAttainmentAt`), so that statements keep the
same meaning.  The small Version 28 lemmas reproduced below are re-proved
here with their original proofs.

Part I (this file, generic): exact rational interval primitives with
soundness proofs, a quadtree certificate checker with a soundness theorem,
a local-maximum escape lemma, and a second-order improvement lemma.  These
combine into a robust criterion: if a kernel-checked quadtree certificate
holds for rational boxes around six facility locations, then EVERY
configuration in those boxes that covers the unit square at a radius R in
the certified range has strictly improvable critical contacts, hence finite
non-attainment at R.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P6R

open Filter Topology

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

def coordClose (x q : RealPoint) (delta : ℝ) : Prop :=
  -delta ≤ x.1 - q.1 ∧ x.1 - q.1 ≤ delta ∧
  -delta ≤ x.2 - q.2 ∧ x.2 - q.2 ≤ delta

/-- Critical points of the reference configuration at radius R
    (identical to `v28Critical`). -/
def Critical (F0 : Fin 6 → RealPoint) (R : ℝ) (x : RealPoint) : Prop :=
  ∀ i : Fin 6, R ^ 2 ≤ sqDist x (F0 i)

/-- Identical to `v28LocalCriticalImprovability`. -/
def LocalImprovable (F0 : Fin 6 → RealPoint) (R : ℝ) : Prop :=
  ∀ delta : ℝ, 0 < delta →
    ∃ G : Fin 6 → RealPoint,
      (∀ i : Fin 6, inUnitSquare (G i)) ∧
      (∀ i : Fin 6, coordClose (G i) (F0 i) delta) ∧
      (∀ x : RealPoint, inUnitSquare x → Critical F0 R x →
        ∃ i : Fin 6, sqDist x (G i) < R ^ 2)

/-- Identical to `v28FiniteNonAttainmentAt`: every finite demand list in
    the square has a six-center covering at some radius strictly below R. -/
def FiniteNonAttainmentAt (R : ℝ) : Prop :=
  ∀ n : ℕ, ∀ P : Fin n → RealPoint,
    (∀ k : Fin n, inUnitSquare (P k)) →
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧
      ∃ G : Fin 6 → RealPoint,
        (∀ i : Fin 6, inUnitSquare (G i)) ∧
        (∀ k : Fin n, ∃ i : Fin 6,
          sqDist (P k) (G i) ≤ s ^ 2)

/-! ## Version 28 lemmas (reproduced with their original proofs) -/

theorem sqDist_symm (x y : RealPoint) : sqDist x y = sqDist y x := by
  dsimp [sqDist]
  ring

theorem sqDist_coordClose_transfer
    (x q f : RealPoint) (r delta : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ delta)
    (hclose : coordClose x q delta)
    (hq : sqDist q f ≤ r^2) :
    sqDist x f ≤ (r + 2*delta)^2 := by
  rcases hclose with ⟨hx1a, hx1b, hx2a, hx2b⟩
  have he1sq : (q.1 - f.1)^2 ≤ r^2 := by
    dsimp [sqDist] at hq
    nlinarith [sq_nonneg (q.2 - f.2)]
  have he2sq : (q.2 - f.2)^2 ≤ r^2 := by
    dsimp [sqDist] at hq
    nlinarith [sq_nonneg (q.1 - f.1)]
  have he1a : -r ≤ q.1 - f.1 := by nlinarith
  have he1b : q.1 - f.1 ≤ r := by nlinarith
  have he2a : -r ≤ q.2 - f.2 := by nlinarith
  have he2b : q.2 - f.2 ≤ r := by nlinarith
  have hp1 : 0 ≤ (delta - (x.1 - q.1)) * (r + (q.1 - f.1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ (delta + (x.1 - q.1)) * (r - (q.1 - f.1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hp3 : 0 ≤ (delta - (x.2 - q.2)) * (r + (q.2 - f.2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hp4 : 0 ≤ (delta + (x.2 - q.2)) * (r - (q.2 - f.2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs1 : 0 ≤ (delta - (x.1 - q.1)) * (delta + (x.1 - q.1)) :=
    mul_nonneg (by linarith) (by linarith)
  have hs2 : 0 ≤ (delta - (x.2 - q.2)) * (delta + (x.2 - q.2)) :=
    mul_nonneg (by linarith) (by linarith)
  dsimp [sqDist] at hq ⊢
  nlinarith [hp1, hp2, hp3, hp4, hs1, hs2]

private theorem sq_radius_mono (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) : s ^ 2 ≤ t ^ 2 := by
  have h1 : 0 ≤ t - s := by linarith
  have h2 : 0 ≤ t + s := by linarith
  nlinarith [mul_nonneg h1 h2]

private theorem strict_sqDist_has_smaller_radius
    (x f : RealPoint) (R : ℝ) (hR : 0 < R)
    (h : sqDist x f < R ^ 2) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ sqDist x f ≤ s ^ 2 := by
  have hd : 0 ≤ sqDist x f := by
    dsimp [sqDist]
    positivity
  have hs := Real.sq_sqrt hd
  have hpos := Real.sqrt_nonneg (sqDist x f)
  have hlt : Real.sqrt (sqDist x f) < R := by
    nlinarith
  exact ⟨Real.sqrt (sqDist x f), hpos, hlt, le_of_eq hs.symm⟩

theorem finite_strict_coverage_has_uniform_radius
    (n : ℕ) (P : Fin n → RealPoint) (F : Fin 6 → RealPoint)
    (R : ℝ) (hR : 0 < R)
    (hstrict : ∀ k : Fin n, ∃ i : Fin 6,
      sqDist (P k) (F i) < R ^ 2) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧
      ∀ k : Fin n, ∃ i : Fin 6,
        sqDist (P k) (F i) ≤ s ^ 2 := by
  classical
  have haux : ∀ S : Finset (Fin n),
      ∃ s : ℝ, 0 ≤ s ∧ s < R ∧
        ∀ k : Fin n, k ∈ S →
          ∃ i : Fin 6, sqDist (P k) (F i) ≤ s ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        refine ⟨0, le_refl 0, hR, ?_⟩
        intro k hk
        simp at hk
    | @insert k S _hk ih =>
        obtain ⟨s, hs0, hsR, hsCover⟩ := ih
        obtain ⟨i, hi⟩ := hstrict k
        obtain ⟨t, ht0, htR, htCover⟩ :=
          strict_sqDist_has_smaller_radius (P k) (F i) R hR hi
        refine ⟨max s t, le_trans hs0 (le_max_left s t),
          max_lt hsR htR, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hEq | hjS
        · subst j
          exact ⟨i, htCover.trans
            (sq_radius_mono t (max s t) ht0 (le_max_right s t))⟩
        · obtain ⟨i', hi'⟩ := hsCover j hjS
          exact ⟨i', hi'.trans
            (sq_radius_mono s (max s t) hs0 (le_max_left s t))⟩
  obtain ⟨s, hs0, hsR, hs⟩ := haux Finset.univ
  exact ⟨s, hs0, hsR, fun k => hs k (Finset.mem_univ k)⟩

theorem finite_noncritical_uniform_slack
    (n : ℕ) (P : Fin n → RealPoint)
    (F0 : Fin 6 → RealPoint)
    (R : ℝ) (hR : 0 < R) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧
      ∀ k : Fin n,
        (∀ i : Fin 6, R ^ 2 ≤ sqDist (P k) (F0 i)) ∨
        (∃ i : Fin 6, sqDist (P k) (F0 i) ≤ s ^ 2) := by
  classical
  let W : Fin n → ℝ → Prop := fun k s =>
    (∀ i : Fin 6, R ^ 2 ≤ sqDist (P k) (F0 i)) ∨
    (∃ i : Fin 6, sqDist (P k) (F0 i) ≤ s ^ 2)
  have hlocal : ∀ k : Fin n,
      ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ W k s := by
    intro k
    by_cases hcrit : ∀ i : Fin 6, R ^ 2 ≤ sqDist (P k) (F0 i)
    · exact ⟨0, le_refl 0, hR, Or.inl hcrit⟩
    · push Not at hcrit
      obtain ⟨i, hi⟩ := hcrit
      obtain ⟨s, hs0, hsR, hsi⟩ :=
        strict_sqDist_has_smaller_radius (P k) (F0 i) R hR hi
      exact ⟨s, hs0, hsR, Or.inr ⟨i, hsi⟩⟩
  have haux : ∀ S : Finset (Fin n),
      ∃ s : ℝ, 0 ≤ s ∧ s < R ∧
        ∀ k : Fin n, k ∈ S → W k s := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        refine ⟨0, le_refl 0, hR, ?_⟩
        intro k hk
        simp at hk
    | @insert k S _hk ih =>
        obtain ⟨s, hs0, hsR, hs⟩ := ih
        obtain ⟨t, ht0, htR, ht⟩ := hlocal k
        refine ⟨max s t, le_trans hs0 (le_max_left s t),
          max_lt hsR htR, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hEq | hjS
        · subst j
          rcases ht with hcrit | ⟨i, hi⟩
          · exact Or.inl hcrit
          · exact Or.inr ⟨i, hi.trans
              (sq_radius_mono t (max s t) ht0 (le_max_right s t))⟩
        · rcases hs j hjS with hcrit | ⟨i, hi⟩
          · exact Or.inl hcrit
          · exact Or.inr ⟨i, hi.trans
              (sq_radius_mono s (max s t) hs0 (le_max_left s t))⟩
  obtain ⟨s, hs0, hsR, hs⟩ := haux Finset.univ
  exact ⟨s, hs0, hsR, fun k => hs k (Finset.mem_univ k)⟩

theorem center_move_coverage_transfer
    (x f g : RealPoint) (r delta : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ delta)
    (hclose : coordClose g f delta)
    (hf : sqDist x f ≤ r ^ 2) :
    sqDist x g ≤ (r + 2 * delta) ^ 2 := by
  have hf' : sqDist f x ≤ r ^ 2 := by
    rw [sqDist_symm f x]
    exact hf
  have hg := sqDist_coordClose_transfer g f x r delta hr hd hclose hf'
  rw [sqDist_symm x g]
  exact hg

/-- Version 28 core theorem (`v28_critical_local_improvement_implies_nonattainment`). -/
theorem improvable_nonattain
    (F0 : Fin 6 → RealPoint) (R : ℝ) (hR : 0 < R)
    (hlocal : LocalImprovable F0 R) :
    FiniteNonAttainmentAt R := by
  intro n P hpoints
  obtain ⟨s, hs0, hsR, hslack⟩ :=
    finite_noncritical_uniform_slack n P F0 R hR
  let delta : ℝ := (R - s) / 4
  have hdelta : 0 < delta := by
    dsimp [delta]
    linarith
  obtain ⟨G, hG, hclose, hcrit⟩ := hlocal delta hdelta
  have hbelow : (s + 2 * delta) ^ 2 < R ^ 2 := by
    have hsum : 0 ≤ s + 2 * delta := by linarith
    have hupper : s + 2 * delta < R := by
      dsimp [delta]
      linarith
    have hp := mul_pos (by linarith : 0 < R - (s + 2 * delta))
      (by linarith : 0 < R + (s + 2 * delta))
    nlinarith
  have hstrict : ∀ k : Fin n, ∃ i : Fin 6,
      sqDist (P k) (G i) < R ^ 2 := by
    intro k
    rcases hslack k with hcritical | ⟨i, hi⟩
    · exact hcrit (P k) (hpoints k) hcritical
    · have htrans := center_move_coverage_transfer
        (P k) (F0 i) (G i) s delta hs0 (le_of_lt hdelta)
        (hclose i) hi
      exact ⟨i, lt_of_le_of_lt htrans hbelow⟩
  obtain ⟨t, ht0, htR, htCover⟩ :=
    finite_strict_coverage_has_uniform_radius n P G R hR hstrict
  exact ⟨t, ht0, htR, G, hG, htCover⟩

/-! ## Exact rational interval primitives -/

/-- A closed axis-parallel rectangle with rational corners. -/
structure Rect where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ

def inRect (r : Rect) (x : RealPoint) : Prop :=
  (r.x0 : ℝ) ≤ x.1 ∧ x.1 ≤ (r.x1 : ℝ) ∧ (r.y0 : ℝ) ≤ x.2 ∧ x.2 ≤ (r.y1 : ℝ)

/-- Upper bound for |x - f| when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def maxAbs (a0 a1 b0 b1 : ℚ) : ℚ := max (a1 - b0) (b1 - a0)

/-- Lower bound for |x - f| when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def minGap (a0 a1 b0 b1 : ℚ) : ℚ := max 0 (max (a0 - b1) (b0 - a1))

/-- Lower bound for w*(x - f) when x ∈ [a0,a1], f ∈ [b0,b1]. -/
def minLin (w a0 a1 b0 b1 : ℚ) : ℚ := min (w * (a0 - b1)) (w * (a1 - b0))

def maxSq (r b : Rect) : ℚ :=
  maxAbs r.x0 r.x1 b.x0 b.x1 ^ 2 + maxAbs r.y0 r.y1 b.y0 b.y1 ^ 2

def minSq (r b : Rect) : ℚ :=
  minGap r.x0 r.x1 b.x0 b.x1 ^ 2 + minGap r.y0 r.y1 b.y0 b.y1 ^ 2

def minDot (w : ℚ × ℚ) (r b : Rect) : ℚ :=
  minLin w.1 r.x0 r.x1 b.x0 b.x1 + minLin w.2 r.y0 r.y1 b.y0 b.y1

theorem maxAbs_sound (a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    (x - f) ^ 2 ≤ ((maxAbs a0 a1 b0 b1 : ℚ) : ℝ) ^ 2 := by
  unfold maxAbs
  push_cast
  set m := max ((a1 : ℝ) - b0) ((b1 : ℝ) - a0) with hm
  have h1 : x - f ≤ m := le_trans (by linarith) (le_max_left _ _)
  have h2 : f - x ≤ m := le_trans (by linarith) (le_max_right _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ m + (x - f) by linarith)]

theorem minGap_sound (a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    ((minGap a0 a1 b0 b1 : ℚ) : ℝ) ^ 2 ≤ (x - f) ^ 2 := by
  unfold minGap
  push_cast
  set g := max (0 : ℝ) (max ((a0 : ℝ) - b1) ((b0 : ℝ) - a1)) with hg
  have hg0 : 0 ≤ g := le_max_left _ _
  have hgle : g ≤ |x - f| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (show (b0 : ℝ) - a1 ≤ -(x - f) by linarith) (neg_le_abs _)
  have h := pow_le_pow_left₀ hg0 hgle 2
  rwa [sq_abs] at h

theorem minLin_sound (w a0 a1 b0 b1 : ℚ) (x f : ℝ)
    (hx0 : (a0 : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ))
    (hf0 : (b0 : ℝ) ≤ f) (hf1 : f ≤ (b1 : ℝ)) :
    ((minLin w a0 a1 b0 b1 : ℚ) : ℝ) ≤ (w : ℝ) * (x - f) := by
  unfold minLin
  push_cast
  rcases le_total 0 (w : ℝ) with hw | hw
  · exact le_trans (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (by linarith) hw)
  · exact le_trans (min_le_right _ _)
      (mul_le_mul_of_nonpos_left (by linarith) hw)

theorem maxSq_sound (r b : Rect) (x f : RealPoint)
    (hx : inRect r x) (hf : inRect b f) :
    sqDist x f ≤ ((maxSq r b : ℚ) : ℝ) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := maxAbs_sound r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := maxAbs_sound r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold sqDist maxSq
  push_cast
  linarith

theorem minSq_sound (r b : Rect) (x f : RealPoint)
    (hx : inRect r x) (hf : inRect b f) :
    ((minSq r b : ℚ) : ℝ) ≤ sqDist x f := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := minGap_sound r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := minGap_sound r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold sqDist minSq
  push_cast
  linarith

theorem minDot_sound (w : ℚ × ℚ) (r b : Rect) (x f : RealPoint)
    (hx : inRect r x) (hf : inRect b f) :
    ((minDot w r b : ℚ) : ℝ) ≤
      (w.1 : ℝ) * (x.1 - f.1) + (w.2 : ℝ) * (x.2 - f.2) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨hf0, hf1, hg0, hg1⟩ := hf
  have h1 := minLin_sound w.1 r.x0 r.x1 b.x0 b.x1 x.1 f.1 hx0 hx1 hf0 hf1
  have h2 := minLin_sound w.2 r.y0 r.y1 b.y0 b.y1 x.2 f.2 hy0 hy1 hg0 hg1
  unfold minDot
  push_cast
  linarith

/-! ## Quadtree certificates -/

/-- Certificate data: rational boxes for the six facilities, the owner
    facility and active set for each of twelve contact types, an escape
    direction `wv k` for each contact type, the improving direction `dv i`
    for each facility, and three rational thresholds. -/
structure CertData where
  box : Fin 6 → Rect
  owner : Fin 12 → Fin 6
  act : Fin 12 → List (Fin 6)
  wv : Fin 12 → ℚ × ℚ
  dv : Fin 6 → ℚ × ℚ
  r2lo : ℚ
  rhi2 : ℚ
  kappa : ℚ

/-- Per-facility test at a contact leaf. -/
def jOK (D : CertData) (r : Rect) (k : Fin 12) (j : Fin 6) : Bool :=
  if j = D.owner k then decide (D.kappa ≤ minDot (D.dv j) r (D.box j))
  else if j ∈ D.act k then decide (0 < minDot (D.wv k) r (D.box j))
  else decide (D.rhi2 < minSq r (D.box j))

/-- The escape direction keeps points of the cell inside the square for
    small positive steps. -/
def inwardOK (w : ℚ × ℚ) (r : Rect) : Bool :=
  (decide (0 ≤ w.1) || decide (0 < r.x0)) &&
  (decide (w.1 ≤ 0) || decide (r.x1 < 1)) &&
  (decide (0 ≤ w.2) || decide (0 < r.y0)) &&
  (decide (w.2 ≤ 0) || decide (r.y1 < 1))

def contactOK (D : CertData) (r : Rect) (k : Fin 12) : Bool :=
  inwardOK (D.wv k) r && (List.finRange 6).all (jOK D r k)

def strictOK (D : CertData) (r : Rect) (i : Fin 6) : Bool :=
  decide (maxSq r (D.box i) < D.r2lo)

inductive QT where
  | S : Fin 6 → QT
  | C : Fin 12 → QT
  | N : QT → QT → QT → QT → QT

def Rect.q00 (r : Rect) : Rect := ⟨r.x0, (r.x0 + r.x1) / 2, r.y0, (r.y0 + r.y1) / 2⟩
def Rect.q10 (r : Rect) : Rect := ⟨(r.x0 + r.x1) / 2, r.x1, r.y0, (r.y0 + r.y1) / 2⟩
def Rect.q01 (r : Rect) : Rect := ⟨r.x0, (r.x0 + r.x1) / 2, (r.y0 + r.y1) / 2, r.y1⟩
def Rect.q11 (r : Rect) : Rect := ⟨(r.x0 + r.x1) / 2, r.x1, (r.y0 + r.y1) / 2, r.y1⟩

def check (D : CertData) : QT → Rect → Bool
  | .S i, r => strictOK D r i
  | .C k, r => contactOK D r k
  | .N a b c d, r =>
      check D a r.q00 && check D b r.q10 && check D c r.q01 && check D d r.q11

theorem inRect_children (r : Rect) (x : RealPoint) (hx : inRect r x) :
    inRect r.q00 x ∨ inRect r.q10 x ∨ inRect r.q01 x ∨ inRect r.q11 x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [inRect, Rect.q00, Rect.q10, Rect.q01, Rect.q11]
  push_cast
  rcases le_total x.1 (((r.x0 : ℝ) + r.x1) / 2) with hx | hx <;>
    rcases le_total x.2 (((r.y0 : ℝ) + r.y1) / 2) with hy | hy
  · exact Or.inl ⟨h0, hx, h2, hy⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h0, hx, hy, h3⟩))
  · exact Or.inr (Or.inl ⟨hx, h1, h2, hy⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hx, h1, hy, h3⟩))

/-- Soundness of the quadtree: every point of the root rectangle lies in a
    leaf whose test succeeded. -/
theorem check_sound (D : CertData) (t : QT) :
    ∀ r : Rect, check D t r = true → ∀ x : RealPoint, inRect r x →
      (∃ i r', inRect r' x ∧ strictOK D r' i = true) ∨
      (∃ k r', inRect r' x ∧ contactOK D r' k = true) := by
  induction t with
  | S i =>
      intro r h x hx
      exact Or.inl ⟨i, r, hx, h⟩
  | C k =>
      intro r h x hx
      exact Or.inr ⟨k, r, hx, h⟩
  | N a b c d iha ihb ihc ihd =>
      intro r h x hx
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
      rcases inRect_children r x hx with h1 | h1 | h1 | h1
      · exact iha _ ha x h1
      · exact ihb _ hb x h1
      · exact ihc _ hc x h1
      · exact ihd _ hd x h1

def BoxesHold (D : CertData) (F : Fin 6 → RealPoint) : Prop :=
  ∀ i : Fin 6, inRect (D.box i) (F i)

theorem strict_leaf_real (D : CertData) (F : Fin 6 → RealPoint)
    (hF : BoxesHold D F) (r : Rect) (i : Fin 6)
    (h : strictOK D r i = true) (x : RealPoint) (hx : inRect r x) :
    sqDist x (F i) < (D.r2lo : ℝ) := by
  have h1 := maxSq_sound r (D.box i) x (F i) hx (hF i)
  have h2 : maxSq r (D.box i) < D.r2lo := by
    simpa [strictOK] using h
  have h3 : ((maxSq r (D.box i) : ℚ) : ℝ) < (D.r2lo : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Real-valued consequences of a successful contact leaf. -/
theorem contact_leaf_real (D : CertData) (F : Fin 6 → RealPoint)
    (hF : BoxesHold D F) (r : Rect) (k : Fin 12)
    (h : contactOK D r k = true) (x : RealPoint) (hx : inRect r x) :
    inwardOK (D.wv k) r = true ∧
    ((D.kappa : ℝ) ≤
      ((D.dv (D.owner k)).1 : ℝ) * (x.1 - (F (D.owner k)).1) +
      ((D.dv (D.owner k)).2 : ℝ) * (x.2 - (F (D.owner k)).2)) ∧
    (∀ j : Fin 6, j ≠ D.owner k → j ∈ D.act k →
      0 < ((D.wv k).1 : ℝ) * (x.1 - (F j).1) +
          ((D.wv k).2 : ℝ) * (x.2 - (F j).2)) ∧
    (∀ j : Fin 6, j ≠ D.owner k → j ∉ D.act k →
      (D.rhi2 : ℝ) < sqDist x (F j)) := by
  simp only [contactOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hin, hall⟩ := h
  refine ⟨hin, ?_, ?_, ?_⟩
  · have hj := hall (D.owner k) (List.mem_finRange _)
    simp [jOK] at hj
    have hc : ((D.kappa : ℚ) : ℝ) ≤ ((minDot (D.dv (D.owner k)) r
        (D.box (D.owner k)) : ℚ) : ℝ) := by exact_mod_cast hj
    exact le_trans hc (minDot_sound _ _ _ x _ hx (hF _))
  · intro j hjne hjact
    have hj := hall j (List.mem_finRange _)
    simp [jOK, hjne, hjact] at hj
    have hc : ((0 : ℚ) : ℝ) < ((minDot (D.wv k) r (D.box j) : ℚ) : ℝ) := by
      exact_mod_cast hj
    have := minDot_sound (D.wv k) r (D.box j) x (F j) hx (hF j)
    push_cast at hc
    linarith
  · intro j hjne hjact
    have hj := hall j (List.mem_finRange _)
    simp [jOK, hjne, hjact] at hj
    have hc : ((D.rhi2 : ℚ) : ℝ) < ((minSq r (D.box j) : ℚ) : ℝ) := by
      exact_mod_cast hj
    have := minSq_sound r (D.box j) x (F j) hx (hF j)
    linarith

/-! ## Escape (local maximum) and improvement lemmas -/

/-- One coordinate stays in [0,1] for small positive steps. -/
theorem coord_eventually (z w : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hneg : w < 0 → 0 < z) (hpos : 0 < w → z < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ z + s * w ∧ z + s * w ≤ 1 := by
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    eventually_nhdsWithin_of_forall (fun s hs => hs)
  have hcont : Tendsto (fun s : ℝ => z + s * w) (𝓝[>] 0) (𝓝 z) := by
    have h0 : Tendsto (fun s : ℝ => z + s * w) (𝓝 0) (𝓝 (z + 0 * w)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    simpa using h0.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have h1 := hcont.eventually_const_lt (hneg hw)
    filter_upwards [h1, hs] with s hs1 hs2
    exact ⟨hs1.le, by nlinarith⟩
  · subst hw
    filter_upwards with s
    simp only [mul_zero, add_zero]
    exact ⟨hz0, hz1⟩
  · have h1 := hcont.eventually_lt_const (hpos hw)
    filter_upwards [h1, hs] with s hs1 hs2
    exact ⟨by nlinarith, hs1.le⟩

/-- A point at which some facility is at squared distance > R^2 while
    every other facility either is also strictly farther than R or recedes
    along a feasible direction w cannot be critical for a covering at R:
    moving along w would produce an uncovered point of the square. -/
theorem escape_contradiction (F : Fin 6 → RealPoint) (R : ℝ)
    (hcover : ∀ y : RealPoint, inUnitSquare y → ∃ i : Fin 6, sqDist y (F i) ≤ R ^ 2)
    (x : RealPoint) (hcrit : Critical F R x) (w : RealPoint)
    (hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), inUnitSquare (x.1 + s * w.1, x.2 + s * w.2))
    (hj : ∀ j : Fin 6, R ^ 2 < sqDist x (F j) ∨
      0 < w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) : False := by
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    eventually_nhdsWithin_of_forall (fun s hs => hs)
  have hid : ∀ (s : ℝ) (j : Fin 6),
      sqDist (x.1 + s * w.1, x.2 + s * w.2) (F j) =
        sqDist x (F j) + 2 * s * (w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) +
          s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
    intro s j
    unfold sqDist
    ring
  have hall : ∀ j : Fin 6, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      R ^ 2 < sqDist (x.1 + s * w.1, x.2 + s * w.2) (F j) := by
    intro j
    rcases hj j with hfar | hesc
    · set p := w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2) with hp
      have hm : 0 < sqDist x (F j) - R ^ 2 := by linarith
      have ht : Tendsto (fun s : ℝ => 2 * s * |p|) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ => 2 * s * |p|) (𝓝 0) (𝓝 (2 * 0 * |p|)) :=
          (tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds
        simpa using h0.mono_left nhdsWithin_le_nhds
      have hev := ht.eventually_lt_const hm
      filter_upwards [hev, hs] with s hs1 hs2
      rw [hid s j]
      have hpa : -|p| ≤ p := neg_abs_le p
      have h2 : 2 * s * (-|p|) ≤ 2 * s * p :=
        mul_le_mul_of_nonneg_left hpa (by linarith)
      have h3 : 0 ≤ s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by positivity
      nlinarith
    · filter_upwards [hs] with s hs1
      rw [hid s j]
      have h2 : 0 < 2 * s * (w.1 * (x.1 - (F j).1) + w.2 * (x.2 - (F j).2)) := by
        positivity
      have h3 : 0 ≤ s ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by positivity
      have h4 := hcrit j
      linarith
  have hev := (eventually_all.2 hall).and hin
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  obtain ⟨i, hi⟩ := hcover _ hs2
  have := hs1 i
  linarith

/-- Second-order expansion along a straight center motion. -/
theorem move_improves (x f : RealPoint) (d1 d2 R t κ : ℝ)
    (hf : sqDist x f ≤ R ^ 2)
    (hκ : κ ≤ d1 * (x.1 - f.1) + d2 * (x.2 - f.2))
    (ht : 0 < t)
    (hsmall : t * (d1 ^ 2 + d2 ^ 2) < 2 * κ) :
    sqDist x (f.1 + t * d1, f.2 + t * d2) < R ^ 2 := by
  have hid : sqDist x (f.1 + t * d1, f.2 + t * d2) =
      sqDist x f - 2 * t * (d1 * (x.1 - f.1) + d2 * (x.2 - f.2)) +
        t * (t * (d1 ^ 2 + d2 ^ 2)) := by
    unfold sqDist
    ring
  rw [hid]
  have h1 : 2 * t * κ ≤ 2 * t * (d1 * (x.1 - f.1) + d2 * (x.2 - f.2)) :=
    mul_le_mul_of_nonneg_left hκ (by linarith)
  have h2 : t * (t * (d1 ^ 2 + d2 ^ 2)) < t * (2 * κ) :=
    mul_lt_mul_of_pos_left hsmall ht
  nlinarith

/-! ## Part II: the generic robust improvability theorem -/

/-- Boolean side conditions on the certificate data. -/
def dataOK (D : CertData) : Bool :=
  decide (0 < D.kappa) &&
  (List.finRange 6).all (fun i =>
    decide (-2 ≤ (D.dv i).1) && decide ((D.dv i).1 ≤ 2) &&
    decide (-2 ≤ (D.dv i).2) && decide ((D.dv i).2 ≤ 2) &&
    decide (1/10 ≤ (D.box i).x0) && decide ((D.box i).x1 ≤ 9/10) &&
    decide (1/10 ≤ (D.box i).y0) && decide ((D.box i).y1 ≤ 9/10))

theorem dataOK_spec (D : CertData) (h : dataOK D = true) :
    (0 : ℝ) < (D.kappa : ℝ) ∧
    ∀ i : Fin 6,
      (-2 : ℝ) ≤ ((D.dv i).1 : ℝ) ∧ ((D.dv i).1 : ℝ) ≤ 2 ∧
      (-2 : ℝ) ≤ ((D.dv i).2 : ℝ) ∧ ((D.dv i).2 : ℝ) ≤ 2 ∧
      (1/10 : ℝ) ≤ ((D.box i).x0 : ℝ) ∧ ((D.box i).x1 : ℝ) ≤ 9/10 ∧
      (1/10 : ℝ) ≤ ((D.box i).y0 : ℝ) ∧ ((D.box i).y1 : ℝ) ≤ 9/10 := by
  simp only [dataOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, hall⟩ := h
  refine ⟨by exact_mod_cast hk, ?_⟩
  intro i
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hall i (List.mem_finRange i)
  have c5 := (Rat.cast_le (K := ℝ)).mpr h5
  have c6 := (Rat.cast_le (K := ℝ)).mpr h6
  have c7 := (Rat.cast_le (K := ℝ)).mpr h7
  have c8 := (Rat.cast_le (K := ℝ)).mpr h8
  push_cast at c5 c6 c7 c8
  refine ⟨?_, ?_, ?_, ?_, c5, c6, c7, c8⟩ <;> [exact_mod_cast h1; exact_mod_cast h2;
    exact_mod_cast h3; exact_mod_cast h4]

/-- A successful `inwardOK` test keeps cell points of the square inside the
    square for small positive steps along the escape direction. -/
theorem inward_eventually (w : ℚ × ℚ) (r : Rect) (h : inwardOK w r = true)
    (x : RealPoint) (hx : inRect r x) (hQ : inUnitSquare x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      inUnitSquare (x.1 + s * (w.1 : ℝ), x.2 + s * (w.2 : ℝ)) := by
  simp only [inwardOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hx
  obtain ⟨q0, q1, q2, q3⟩ := hQ
  have e1 := coord_eventually x.1 (w.1 : ℝ) q0 q1
    (fun hw => by
      rcases h1 with h | h
      · exact absurd (show (0 : ℝ) ≤ w.1 by exact_mod_cast h) (not_le.mpr hw)
      · have : (0 : ℝ) < r.x0 := by exact_mod_cast h
        linarith)
    (fun hw => by
      rcases h2 with h | h
      · exact absurd (show (w.1 : ℝ) ≤ 0 by exact_mod_cast h) (not_le.mpr hw)
      · have : (r.x1 : ℝ) < 1 := by exact_mod_cast h
        linarith)
  have e2 := coord_eventually x.2 (w.2 : ℝ) q2 q3
    (fun hw => by
      rcases h3 with h | h
      · exact absurd (show (0 : ℝ) ≤ w.2 by exact_mod_cast h) (not_le.mpr hw)
      · have : (0 : ℝ) < r.y0 := by exact_mod_cast h
        linarith)
    (fun hw => by
      rcases h4 with h | h
      · exact absurd (show (w.2 : ℝ) ≤ 0 by exact_mod_cast h) (not_le.mpr hw)
      · have : (r.y1 : ℝ) < 1 := by exact_mod_cast h
        linarith)
  filter_upwards [e1, e2] with s hs1 hs2
  exact ⟨hs1.1, hs1.2, hs2.1, hs2.2⟩

/-- The root rectangle of every certificate is the closed unit square. -/
def unitRect : Rect := ⟨0, 1, 0, 1⟩

theorem inUnitSquare_inRect (x : RealPoint) (hx : inUnitSquare x) :
    inRect unitRect x := by
  obtain ⟨a, b, c, d⟩ := hx
  simp only [inRect, unitRect]
  push_cast
  exact ⟨a, b, c, d⟩

/-- ROBUST CRITERION.  If the certificate data pass `dataOK` and the
    quadtree passes `check` on the unit square, then EVERY configuration F
    lying in the facility boxes and covering the closed unit square at a
    radius R with `r2lo ≤ R^2 ≤ rhi2` has arbitrarily small square-feasible
    perturbations that strictly improve all of its critical points.

    No optimality, symmetry or contact-completeness assumption is made on F:
    the critical-point localization and active incidences are derived. -/
theorem robust_improvable (D : CertData) (hD : dataOK D = true) (T : QT)
    (hT : check D T unitRect = true)
    (F : Fin 6 → RealPoint) (hF : BoxesHold D F) (R : ℝ)
    (hlo : (D.r2lo : ℝ) ≤ R ^ 2) (hhi : R ^ 2 ≤ (D.rhi2 : ℝ))
    (hcover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) :
    LocalImprovable F R := by
  obtain ⟨hκ, hdb⟩ := dataOK_spec D hD
  intro delta hdelta
  set κ : ℝ := (D.kappa : ℝ) with hκdef
  set t : ℝ := min (delta / 2) (min (1 / 20) (κ / 8)) with htdef
  have ht0 : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have ht1 : t ≤ delta / 2 := min_le_left _ _
  have ht2 : t ≤ 1 / 20 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht3 : t ≤ κ / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨fun i => ((F i).1 + t * ((D.dv i).1 : ℝ), (F i).2 + t * ((D.dv i).2 : ℝ)),
    ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d1, d2, d3, d4, b1, b2, b3, b4⟩ := hdb i
    obtain ⟨f1, f2, f3, f4⟩ := hF i
    have e1 : -(2 * t) ≤ t * ((D.dv i).1 : ℝ) := by nlinarith
    have e2 : t * ((D.dv i).1 : ℝ) ≤ 2 * t := by nlinarith
    have e3 : -(2 * t) ≤ t * ((D.dv i).2 : ℝ) := by nlinarith
    have e4 : t * ((D.dv i).2 : ℝ) ≤ 2 * t := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro i
    obtain ⟨d1, d2, d3, d4, -, -, -, -⟩ := hdb i
    have e1 : -(2 * t) ≤ t * ((D.dv i).1 : ℝ) := by nlinarith
    have e2 : t * ((D.dv i).1 : ℝ) ≤ 2 * t := by nlinarith
    have e3 : -(2 * t) ≤ t * ((D.dv i).2 : ℝ) := by nlinarith
    have e4 : t * ((D.dv i).2 : ℝ) ≤ 2 * t := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro x hxQ hcrit
    rcases check_sound D T unitRect hT x (inUnitSquare_inRect x hxQ) with
      ⟨i, r', hxr, hs⟩ | ⟨k, r', hxr, hc⟩
    · exfalso
      have h1 := strict_leaf_real D F hF r' i hs x hxr
      have h2 := hcrit i
      linarith
    · obtain ⟨hin, hown, hesc, hfar⟩ := contact_leaf_real D F hF r' k hc x hxr
      have hσ : sqDist x (F (D.owner k)) ≤ R ^ 2 := by
        by_contra hnot
        push Not at hnot
        apply escape_contradiction F R hcover x hcrit
          (((D.wv k).1 : ℝ), ((D.wv k).2 : ℝ))
        · exact inward_eventually (D.wv k) r' hin x hxr hxQ
        · intro j
          by_cases hj : j = D.owner k
          · left
            rw [hj]
            exact hnot
          · by_cases hja : j ∈ D.act k
            · right
              exact hesc j hj hja
            · left
              have := hfar j hj hja
              linarith
      refine ⟨D.owner k, ?_⟩
      obtain ⟨d1, d2, d3, d4, -, -, -, -⟩ := hdb (D.owner k)
      have hsq : ((D.dv (D.owner k)).1 : ℝ) ^ 2 + ((D.dv (D.owner k)).2 : ℝ) ^ 2 ≤ 8 := by
        nlinarith
      have hsmall : t * (((D.dv (D.owner k)).1 : ℝ) ^ 2 +
          ((D.dv (D.owner k)).2 : ℝ) ^ 2) < 2 * κ := by
        have : t * (((D.dv (D.owner k)).1 : ℝ) ^ 2 +
            ((D.dv (D.owner k)).2 : ℝ) ^ 2) ≤ t * 8 :=
          mul_le_mul_of_nonneg_left hsq ht0.le
        linarith
      exact move_improves x (F (D.owner k)) _ _ R t κ hσ hown ht0 hsmall

/-- Robust finite non-attainment at R. -/
theorem robust_nonattain (D : CertData) (hD : dataOK D = true) (T : QT)
    (hT : check D T unitRect = true)
    (F : Fin 6 → RealPoint) (hF : BoxesHold D F) (R : ℝ) (hR : 0 < R)
    (hlo : (D.r2lo : ℝ) ≤ R ^ 2) (hhi : R ^ 2 ≤ (D.rhi2 : ℝ))
    (hcover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) :
    FiniteNonAttainmentAt R :=
  improvable_nonattain F R hR (robust_improvable D hD T hT F hF R hlo hhi hcover)

/-- A point that every facility box keeps at squared distance at least
    `r2lo` forces any covering radius of a boxed configuration up to
    `r2lo`. -/
theorem point_forces_lo (D : CertData) (F : Fin 6 → RealPoint) (hF : BoxesHold D F)
    (p : ℚ × ℚ) (hp : inUnitSquare ((p.1 : ℝ), (p.2 : ℝ)))
    (hmin : (List.finRange 6).all
      (fun i => decide (D.r2lo ≤ minSq ⟨p.1, p.1, p.2, p.2⟩ (D.box i))) = true)
    (R : ℝ)
    (hcover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) :
    (D.r2lo : ℝ) ≤ R ^ 2 := by
  obtain ⟨i, hi⟩ := hcover _ hp
  simp only [List.all_eq_true, decide_eq_true_eq] at hmin
  have h1 := hmin i (List.mem_finRange i)
  have h2 : ((D.r2lo : ℚ) : ℝ) ≤ ((minSq ⟨p.1, p.1, p.2, p.2⟩ (D.box i) : ℚ) : ℝ) := by
    exact_mod_cast h1
  have hpr : inRect ⟨p.1, p.1, p.2, p.2⟩ ((p.1 : ℝ), (p.2 : ℝ)) := by
    simp only [inRect]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  have h3 := minSq_sound _ (D.box i) _ (F i) hpr (hF i)
  linarith

/-- Trees without contact leaves. -/
def noC : QT → Bool
  | .S _ => true
  | .C _ => false
  | .N a b c d => noC a && noC b && noC c && noC d

theorem check_sound_strict (D : CertData) (t : QT) :
    ∀ r : Rect, noC t = true → check D t r = true → ∀ x : RealPoint, inRect r x →
      ∃ i r', inRect r' x ∧ strictOK D r' i = true := by
  induction t with
  | S i =>
      intro r _ h x hx
      exact ⟨i, r, hx, h⟩
  | C k =>
      intro r hn _ _ _
      simp [noC] at hn
  | N a b c d iha ihb ihc ihd =>
      intro r hn h x hx
      simp only [check, noC, Bool.and_eq_true] at h hn
      obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
      obtain ⟨⟨⟨na, nb⟩, nc⟩, nd⟩ := hn
      rcases inRect_children r x hx with h1 | h1 | h1 | h1
      · exact iha _ na ha x h1
      · exact ihb _ nb hb x h1
      · exact ihc _ nc hc x h1
      · exact ihd _ nd hd x h1

/-- A strict-only quadtree for degenerate (point) boxes is an explicit
    covering of the whole closed square at squared radius `r2lo`. -/
theorem tree_cover (D : CertData) (T : QT) (hT : check D T unitRect = true)
    (hN : noC T = true) (F : Fin 6 → RealPoint) (hF : BoxesHold D F) :
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ (D.r2lo : ℝ) := by
  intro x hx
  obtain ⟨i, r', hxr, hs⟩ :=
    check_sound_strict D T unitRect hN hT x (inUnitSquare_inRect x hx)
  exact ⟨i, (strict_leaf_real D F hF r' i hs x hxr).le⟩


/-! ## Part III: the Melissen--Schuur instance (unconditional)

Center index order: 0,1,2 = upper row left to right; 3,4,5 = lower row
right to left.  `msCenter` rounds the Melissen--Schuur centers (computed in
this session to 60 digits: a = 0.141644943635..., u = 0.736989415317...,
c = 0.818137758893..., v = 0.758985179138..., R_MS = 0.298727062236919...)
to six decimals.  The boxes have half-width 1/2000 in each coordinate.
The two quadtrees were generated by an exact-rational Python search and are
checked here by kernel evaluation (`decide +kernel`); the generator is not
trusted. -/

def msCenter : Fin 6 → ℚ × ℚ :=
  ![((28329/200000 : ℚ), (736989/1000000 : ℚ)),
    ((459783/1000000 : ℚ), (151797/200000 : ℚ)),
    ((409069/500000 : ℚ), (763011/1000000 : ℚ)),
    ((171671/200000 : ℚ), (263011/1000000 : ℚ)),
    ((540217/1000000 : ℚ), (48203/200000 : ℚ)),
    ((90931/500000 : ℚ), (236989/1000000 : ℚ))]

def boxHalf : ℚ := 1 / 2000

def msBox (i : Fin 6) : Rect :=
  ⟨(msCenter i).1 - boxHalf, (msCenter i).1 + boxHalf,
   (msCenter i).2 - boxHalf, (msCenter i).2 + boxHalf⟩

/-- Owner facility of each contact type (corners A0,A3,A4,A7; top-edge
    A1,A2; bottom-edge A5,A6; side A8,A9; interior triple points A10,A11). -/
def msOwner : Fin 12 → Fin 6 := ![0, 0, 1, 2, 3, 3, 4, 5, 5, 2, 1, 1]

/-- Active facility sets of the twelve contact types. -/
def msAct : Fin 12 → List (Fin 6) :=
  ![[0], [0, 1], [1, 2], [2], [3], [3, 4], [4, 5], [5], [0, 5], [2, 3],
    [1, 4, 5], [1, 2, 4]]

/-- Escape directions used in the local-maximum argument. -/
def msW : Fin 12 → ℚ × ℚ :=
  ![(0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, -1),
    (0, 1), (0, 1), (-2, 1)]

/-- Improving facility directions. -/
def msD : Fin 6 → ℚ × ℚ := ![(0, 1), (2, -1), (1, 0), (0, -1), (-1, 0), (-1, 0)]

/-- 0.298 -/
def Rlo : ℚ := 149 / 500
/-- 0.2988 -/
def Rhi : ℚ := 747 / 2500

def msData : CertData where
  box := msBox
  owner := msOwner
  act := msAct
  wv := msW
  dv := msD
  r2lo := Rlo ^ 2
  rhi2 := Rhi ^ 2
  kappa := 1 / 20

/-- Localization quadtree: strict leaves and contact leaves. -/
def msTree : QT :=
  (.N (.N (.N (.N (.C 7) (.S 5) (.S 5) (.S 5)) (.S 5) (.S 5) (.S 5)) (.N (.N (.S 5) (.C 6) (.S
  5) (.S 4)) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.C 8) (.S 5)) (.S 5))
  (.N (.S 5) (.S 4) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.C 10) (.N (.S 5) (.S 5) (.N (.S 5) (.S
  5) (.S 5) (.N (.S 5) (.N (.S 5) (.S 5) (.S 5) (.S 1)) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S
  1))) (.N (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.S 1))) (.N (.S 5) (.N (.S 5) (.S
  5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1)) (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)
  (.S 1)) (.S 1)) (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1))) (.N (.N
  (.S 5) (.C 10) (.N (.S 5) (.C 10) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5)
  (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.S 1) (.S 1)
  (.S 1)) (.S 1) (.S 1)) (.S 1)))) (.N (.C 10) (.C 10) (.N (.N (.C 10) (.C 10) (.S 5) (.C 10))
  (.C 10) (.N (.N (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.C 10) (.S 1) (.S 1))) (.C 10) (.S 1) (.S
  1)) (.C 10) (.S 1) (.S 1)) (.C 10)) (.C 10))) (.C 10)) (.C 10) (.N (.N (.N (.N (.S 5) (.N (.S
  5) (.S 5) (.S 1) (.S 1)) (.S 1) (.S 1)) (.N (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)
  (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.C
  10)))) (.N (.S 4) (.S 4) (.C 10) (.S 4)))) (.N (.N (.S 4) (.N (.S 4) (.C 5) (.S 4) (.S 3)) (.S
  4) (.S 3)) (.N (.S 3) (.N (.S 3) (.C 4) (.S 3) (.S 3)) (.S 3) (.S 3)) (.N (.S 4) (.S 3) (.S 4)
  (.N (.S 3) (.S 3) (.N (.S 4) (.S 3) (.S 4) (.N (.S 4) (.S 3) (.S 4) (.N (.S 3) (.S 3) (.S 4)
  (.S 3)))) (.S 3))) (.S 3)) (.N (.S 0) (.N (.N (.S 0) (.N (.N (.N (.S 0) (.S 1) (.S 0) (.S 0))
  (.S 1) (.S 0) (.S 1)) (.S 1) (.S 0) (.S 1)) (.S 0) (.S 0)) (.S 1) (.S 0) (.S 1)) (.N (.S 0)
  (.S 0) (.N (.S 0) (.S 0) (.C 0) (.S 0)) (.S 0)) (.N (.S 0) (.S 1) (.N (.S 0) (.S 1) (.C 1) (.S
  1)) (.S 1))) (.N (.N (.N (.S 1) (.C 11) (.S 1) (.S 1)) (.N (.N (.C 11) (.N (.N (.C 11) (.N (.C
  11) (.S 4) (.C 11) (.N (.C 11) (.S 4) (.C 11) (.C 11))) (.C 11) (.C 11)) (.N (.N (.S 4) (.N
  (.S 4) (.S 4) (.S 4) (.S 2)) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2) (.S 2) (.S 2))
  (.C 11) (.S 2)) (.C 11) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 1) (.S 2)) (.N (.S 2) (.N (.S 2) (.C
  9) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.N (.S 1) (.S 2) (.C 2) (.S 2)))
  (.N (.S 2) (.S 2) (.S 2) (.N (.S 2) (.S 2) (.S 2) (.C 3)))))

theorem msData_ok : dataOK msData = true := by decide +kernel

theorem msTree_ok : check msData msTree unitRect = true := by decide +kernel

theorem msCorner_ok : (List.finRange 6).all
    (fun i => decide (msData.r2lo ≤ minSq ⟨0, 0, 1, 1⟩ (msData.box i))) = true := by
  decide +kernel

/-- Degenerate boxes at the rational centers; strict threshold Rhi^2. -/
def ptData : CertData :=
  { msData with
    box := fun i => ⟨(msCenter i).1, (msCenter i).1, (msCenter i).2, (msCenter i).2⟩
    r2lo := Rhi ^ 2 }

/-- Covering quadtree for the explicit rational configuration at Rhi. -/
def coverTree : QT :=
  (.N (.N (.S 5) (.N (.N (.S 5) (.N (.S 5) (.N (.S 5) (.N (.N (.S 5) (.N (.N (.N (.S 5) (.S 4)
  (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S 4) (.S 4) (.S
  4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5) (.N
  (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.N (.S 5)
  (.S 5) (.N (.S 5) (.S 0) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0)
  (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0) (.S 0) (.S 0)) (.S 0)) (.S 5)) (.S 5)) (.N (.S 5)
  (.S 4) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.N (.S 4) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5)
  (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.N (.S 5)
  (.S 5) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5)
  (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5)
  (.S 1))) (.N (.S 5) (.N (.S 5) (.S 4) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.N
  (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1))) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.N
  (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1)) (.N
  (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1))) (.N (.S 4) (.S 4) (.N (.N (.S
  4) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)))) (.N (.S 4) (.S 4) (.N
  (.S 4) (.S 4) (.N (.S 4) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 4)))) (.N (.N (.S 4) (.N (.S 4) (.N
  (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.S 4) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S
  3)) (.S 4) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 4) (.S 3)) (.S 3) (.N (.S 4) (.S
  3) (.S 4) (.N (.S 3) (.S 3) (.S 4) (.S 3))) (.S 3)) (.N (.S 0) (.N (.N (.S 0) (.S 1) (.S 0)
  (.S 0)) (.S 1) (.S 0) (.S 1)) (.S 0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 1) (.N (.S 0) (.S 0) (.S
  0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.S 1)) (.S
  1)) (.S 1)) (.S 1))) (.S 1)) (.S 1))) (.N (.N (.N (.S 1) (.N (.S 1) (.N (.S 4) (.S 4) (.S 1)
  (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.N (.N (.N (.S 4) (.S 4) (.N (.S 1) (.N (.S 4) (.S 4)
  (.S 1) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.S 1) (.S 1)) (.N (.N (.S 4) (.N (.S 4) (.S 4) (.S
  4) (.N (.S 4) (.S 4) (.S 2) (.S 2))) (.N (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.S
  2)) (.N (.S 4) (.S 2) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 4) (.S 1) (.S 1)) (.N (.N (.S 4) (.S
  4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2))) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))
  (.S 1) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2))) (.N (.N (.S
  4) (.S 4) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 4) (.N (.S
  4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 4) (.S 2) (.S
  2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.S 1)) (.S 2)) (.S 2) (.S
  2) (.S 2)) (.S 1) (.S 2)) (.N (.S 2) (.N (.S 2) (.N (.S 3) (.N (.S 3) (.S 3) (.S 2) (.N (.S 3)
  (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S
  2) (.N (.S 2) (.S 3) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S 2)))) (.S 2)
  (.S 2)) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.N (.S 1) (.S 2) (.N (.S 1)
  (.S 2) (.N (.S 1) (.S 2) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1)
  (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.S 2)))) (.S 2))) (.S 2)) (.S 2)) (.S 2)))
  (.S 2)))

theorem coverTree_ok : check ptData coverTree unitRect = true := by decide +kernel

theorem coverTree_noC : noC coverTree = true := by decide +kernel

/-! ## Part IV: concrete consequences -/

/-- The explicit rational six-center configuration. -/
noncomputable def msPoint (i : Fin 6) : RealPoint :=
  (((msCenter i).1 : ℝ), ((msCenter i).2 : ℝ))

theorem boxes_in_square (F : Fin 6 → RealPoint) (hF : ∀ i, inRect (msBox i) (F i)) :
    ∀ i, inUnitSquare (F i) := by
  obtain ⟨-, hdb⟩ := dataOK_spec msData msData_ok
  intro i
  obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := hdb i
  obtain ⟨f1, f2, f3, f4⟩ := hF i
  change (1/10 : ℝ) ≤ ((msBox i).x0 : ℝ) at b1
  change ((msBox i).x1 : ℝ) ≤ 9/10 at b2
  change (1/10 : ℝ) ≤ ((msBox i).y0 : ℝ) at b3
  change ((msBox i).y1 : ℝ) ≤ 9/10 at b4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem msPoint_boxes : ∀ i, inRect (msBox i) (msPoint i) := by
  intro i
  simp only [inRect, msBox, msPoint, boxHalf]
  push_cast
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem msPoint_in_square : ∀ i, inUnitSquare (msPoint i) :=
  boxes_in_square msPoint msPoint_boxes

/-- AREA UPPER BOUND (unconditional): the explicit rational configuration
    covers the closed unit square with six closed disks of radius 0.2988. -/
theorem area_cover_Rhi :
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (msPoint i) ≤ (Rhi : ℝ) ^ 2 := by
  have hF : BoxesHold ptData msPoint := by
    intro i
    simp only [inRect, ptData, msPoint]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  intro x hx
  obtain ⟨i, hi⟩ := tree_cover ptData coverTree coverTree_ok coverTree_noC msPoint hF x hx
  refine ⟨i, ?_⟩
  have : ((ptData.r2lo : ℚ) : ℝ) = (Rhi : ℝ) ^ 2 := by
    simp only [ptData]
    push_cast
    rfl
  linarith

/-- ROBUST NON-ATTAINMENT NEAR MELISSEN--SCHUUR (unconditional).
    For EVERY six-center configuration F whose centers lie within 1/2000
    (in each coordinate) of the rational Melissen--Schuur centers, and every
    radius 0 ≤ R ≤ 0.2988 at which F covers the closed unit square, all
    critical points of F at R are strictly improvable by arbitrarily small
    square-feasible motions, and every finite demand set in the square can be
    covered by six square-feasible centers at a radius strictly below R.
    The covering radius is also forced to be at least 0.298. -/
theorem ms_robust (F : Fin 6 → RealPoint) (hF : ∀ i, inRect (msBox i) (F i))
    (R : ℝ) (hR0 : 0 ≤ R) (hRhi : R ≤ (Rhi : ℝ))
    (hcover : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) :
    (Rlo : ℝ) ≤ R ∧ LocalImprovable F R ∧ FiniteNonAttainmentAt R := by
  have hB : BoxesHold msData F := hF
  have hcorner : inUnitSquare (((0 : ℚ) : ℝ), ((1 : ℚ) : ℝ)) := by
    push_cast
    exact ⟨le_refl _, zero_le_one, zero_le_one, le_refl _⟩
  have hlo := point_forces_lo msData F hB (0, 1) hcorner msCorner_ok R hcover
  have hlo' : (Rlo : ℝ) ^ 2 ≤ R ^ 2 := by
    have : ((msData.r2lo : ℚ) : ℝ) = (Rlo : ℝ) ^ 2 := by
      simp only [msData]
      push_cast
      rfl
    linarith
  have hRlo0 : (0 : ℝ) < Rlo := by
    simp only [Rlo]
    norm_num
  have hRloR : (Rlo : ℝ) ≤ R := by nlinarith
  have hRpos : 0 < R := lt_of_lt_of_le hRlo0 hRloR
  have hhi : R ^ 2 ≤ ((msData.rhi2 : ℚ) : ℝ) := by
    have : ((msData.rhi2 : ℚ) : ℝ) = (Rhi : ℝ) ^ 2 := by
      simp only [msData]
      push_cast
      rfl
    rw [this]
    nlinarith
  have himp := robust_improvable msData msData_ok msTree msTree_ok F hB R hlo hhi hcover
  exact ⟨hRloR, himp, improvable_nonattain F R hRpos himp⟩

/-- Non-vacuity of `ms_robust`: its hypotheses are satisfied by the explicit
    rational configuration at radius 0.2988 (so the boxes contain a genuine
    covering configuration). -/
theorem ms_robust_nonvacuous :
    ∃ F : Fin 6 → RealPoint, (∀ i, inRect (msBox i) (F i)) ∧
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ (Rhi : ℝ) ∧
        ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2 := by
  refine ⟨msPoint, msPoint_boxes, Rhi, ?_, le_refl _, area_cover_Rhi⟩
  simp only [Rhi]
  norm_num

/-! ## Part V: conditional classification of the p = 6 problem -/

/-- R is the exact continuous-area optimum (theorem shapes A and B of the
    handoff): some square-feasible configuration covers at R, and no
    square-feasible configuration covers at any r ≥ 0 smaller than R. -/
def OptimalAt (R : ℝ) : Prop :=
  (∃ F : Fin 6 → RealPoint, (∀ i, inUnitSquare (F i)) ∧
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) ∧
  (∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) →
    ∀ r : ℝ, 0 ≤ r →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) → R ≤ r)

/-- EXTERNAL HYPOTHESIS (not proved here; literature-dependent).
    Some globally optimal six-disk covering of the closed unit square has
    each center within 1/2000 (coordinatewise) of the rational
    Melissen--Schuur centers `msCenter`.  It follows from the published claim
    that the Melissen--Schuur configuration is globally optimal (Messine 2019,
    doi:10.1063/1.5089991; Cafieri--Hansen--Messine 2022,
    doi:10.1007/s10898-021-01007-0) together with the numerical location of
    that configuration. -/
def MSOptimumHyp : Prop :=
  ∃ F : Fin 6 → RealPoint, (∀ i, inRect (msBox i) (F i)) ∧
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ R ^ 2) ∧
      ∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) →
        ∀ r : ℝ, 0 ≤ r →
        (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) → R ≤ r

/-- Conditional classification at the exact optimum: under `MSOptimumHyp`
    the optimal radius R lies in [0.298, 0.2988] and finite non-attainment
    holds at R. -/
theorem p6_nonattain_at_opt (H : MSOptimumHyp) :
    ∃ R : ℝ, OptimalAt R ∧ (Rlo : ℝ) ≤ R ∧ R ≤ (Rhi : ℝ) ∧ FiniteNonAttainmentAt R := by
  obtain ⟨F, hF, R, hR0, hcov, hopt⟩ := H
  have hRhi0 : (0 : ℝ) ≤ Rhi := by
    simp only [Rhi]
    norm_num
  have hRhi : R ≤ (Rhi : ℝ) := hopt msPoint msPoint_in_square Rhi hRhi0 area_cover_Rhi
  obtain ⟨hlo, -, hna⟩ := ms_robust F hF R hR0 hRhi hcov
  exact ⟨R, ⟨⟨F, boxes_in_square F hF, hcov⟩, hopt⟩, hlo, hRhi, hna⟩

/-! ### Literal formulation with ρ_6 as an infimum -/

def unitSquare : Set RealPoint := {x | inUnitSquare x}

/-- Radii s ≥ 0 at which six square-feasible closed disks cover V. -/
def coverRadii (V : Set RealPoint) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) ∧
    ∀ x ∈ V, ∃ i : Fin 6, sqDist x (G i) ≤ s ^ 2}

/-- ρ_6(V) = inf over square-feasible six-center tuples of the maximal
    nearest-center distance over V (ρ_6(∅) = 0). -/
noncomputable def rho6 (V : Set RealPoint) : ℝ := sInf (coverRadii V)

theorem rho6_square_eq (R : ℝ) (hR0 : 0 ≤ R) (hopt : OptimalAt R) :
    rho6 unitSquare = R := by
  apply IsLeast.csInf_eq
  obtain ⟨⟨F, hFQ, hFc⟩, hlow⟩ := hopt
  refine ⟨⟨hR0, F, hFQ, fun x hx => hFc x hx⟩, ?_⟩
  rintro s ⟨hs0, G, hGQ, hGc⟩
  exact hlow G hGQ s hs0 (fun x hx => hGc x hx)

theorem rho6_finite_lt (R : ℝ) (hna : FiniteNonAttainmentAt R)
    (V : Set RealPoint) (hV : V.Finite) (hVQ : V ⊆ unitSquare) :
    rho6 V < R := by
  classical
  set S := hV.toFinset with hS
  let P : Fin S.card → RealPoint := fun k => (S.equivFin.symm k : RealPoint)
  have hP : ∀ k, inUnitSquare (P k) := by
    intro k
    have hk : (S.equivFin.symm k : RealPoint) ∈ S := (S.equivFin.symm k).2
    exact hVQ ((Set.Finite.mem_toFinset hV).mp hk)
  obtain ⟨t, ht0, htR, G, hGQ, hGc⟩ := hna S.card P hP
  have hmem : t ∈ coverRadii V := by
    refine ⟨ht0, G, hGQ, ?_⟩
    intro x hx
    have hxS : x ∈ S := (Set.Finite.mem_toFinset hV).mpr hx
    obtain ⟨i, hi⟩ := hGc (S.equivFin ⟨x, hxS⟩)
    refine ⟨i, ?_⟩
    have hPx : P (S.equivFin ⟨x, hxS⟩) = x := by
      simp [P]
    rw [hPx] at hi
    exact hi
  have hbdd : BddBelow (coverRadii V) := ⟨0, fun s hs => hs.1⟩
  exact lt_of_le_of_lt (csInf_le hbdd hmem) htR

/-- MAIN CONDITIONAL THEOREM (finite non-attainment for p = 6).
    Assuming `MSOptimumHyp`, every finite subset V of the closed unit square
    satisfies ρ_6(V) < ρ_6([0,1]^2) = R_6^*. -/
theorem p6_nonattain (H : MSOptimumHyp) :
    ∀ V : Set RealPoint, V.Finite → V ⊆ unitSquare → rho6 V < rho6 unitSquare := by
  obtain ⟨R, hopt, hlo, -, hna⟩ := p6_nonattain_at_opt H
  have hRlo0 : (0 : ℝ) ≤ Rlo := by
    simp only [Rlo]
    norm_num
  have hR0 : 0 ≤ R := le_trans hRlo0 hlo
  rw [rho6_square_eq R hR0 hopt]
  intro V hV hVQ
  exact rho6_finite_lt R hna V hV hVQ

/-- Equivalent contrapositive (unconditional): finite attainment for p = 6
    would refute the global optimality of every configuration within 1/2000
    of the Melissen--Schuur centers. -/
theorem p6_attain_refutes (hatt : ∃ V : Set RealPoint, V.Finite ∧ V ⊆ unitSquare ∧
    rho6 V = rho6 unitSquare) : ¬ MSOptimumHyp := by
  intro H
  obtain ⟨V, hV, hVQ, heq⟩ := hatt
  have := p6_nonattain H V hV hVQ
  linarith

/-! ## Part VI: existence of an optimal covering, symmetry, and the
## reduction of non-attainment to a purely geometric localization statement

No optimality or literature hypothesis is used in this part. -/

theorem coverRadii_bdd (V : Set RealPoint) : BddBelow (coverRadii V) :=
  ⟨0, fun _ hs => hs.1⟩

theorem coverRadii_square_nonempty : (coverRadii unitSquare).Nonempty := by
  refine ⟨Rhi, ?_, msPoint, msPoint_in_square, fun x hx => area_cover_Rhi x hx⟩
  simp only [Rhi]
  norm_num

/-- The feasible configuration space Q^6 as a subset of (ℝ × ℝ)^6. -/
def SqConfig : Set (Fin 6 → RealPoint) :=
  Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

theorem sqConfig_compact : IsCompact SqConfig :=
  isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)

theorem mem_sqConfig (F : Fin 6 → RealPoint) :
    F ∈ SqConfig ↔ ∀ i, inUnitSquare (F i) := by
  constructor
  · intro h i
    have hi : F i ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := h i (Set.mem_univ i)
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2.1, hi.2.2⟩
  · intro h i _
    obtain ⟨a, b, c, d⟩ := h i
    exact Set.mem_prod.2 ⟨⟨a, b⟩, ⟨c, d⟩⟩

/-- EXISTENCE OF AN OPTIMAL COVERING (unconditional, by compactness):
    some square-feasible configuration covers the closed unit square at the
    radius R* = ρ₆(Q), and R* is a lower bound for every covering radius. -/
theorem exists_optimal_cover :
    ∃ F : Fin 6 → RealPoint, (∀ i, inUnitSquare (F i)) ∧ 0 ≤ rho6 unitSquare ∧
      (∀ x : RealPoint, inUnitSquare x →
        ∃ i : Fin 6, sqDist x (F i) ≤ (rho6 unitSquare) ^ 2) ∧
      (∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) → ∀ r : ℝ, 0 ≤ r →
        (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) →
        rho6 unitSquare ≤ r) := by
  obtain ⟨s, -, hs_lim, hs_mem⟩ :=
    exists_seq_tendsto_sInf coverRadii_square_nonempty (coverRadii_bdd _)
  have hchoice : ∀ n, ∃ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) ∧
      ∀ x ∈ unitSquare, ∃ i : Fin 6, sqDist x (G i) ≤ (s n) ^ 2 :=
    fun n => (hs_mem n).2
  choose G hGQ hGc using hchoice
  obtain ⟨F, hFK, φ, hφ, hlim⟩ :=
    sqConfig_compact.tendsto_subseq (x := G) (fun n => (mem_sqConfig _).2 (hGQ n))
  have hR0 : 0 ≤ rho6 unitSquare :=
    le_csInf coverRadii_square_nonempty (fun _ hb => hb.1)
  refine ⟨F, (mem_sqConfig F).1 hFK, hR0, ?_, ?_⟩
  · intro x hx
    by_contra hno
    push Not at hno
    have hs' : Tendsto (fun n => (s (φ n)) ^ 2) atTop (𝓝 ((rho6 unitSquare) ^ 2)) :=
      (hs_lim.comp hφ.tendsto_atTop).pow 2
    have hd : ∀ i, Tendsto (fun n => sqDist x (G (φ n) i)) atTop
        (𝓝 (sqDist x (F i))) := by
      intro i
      have hc : Continuous (fun H : Fin 6 → RealPoint => sqDist x (H i)) := by
        unfold sqDist
        fun_prop
      exact (hc.tendsto F).comp hlim
    have hev : ∀ i, ∀ᶠ n in atTop, (s (φ n)) ^ 2 < sqDist x (G (φ n) i) :=
      fun i => hs'.eventually_lt (hd i) (hno i)
    obtain ⟨n, hn⟩ := (eventually_all.2 hev).exists
    obtain ⟨i, hi⟩ := hGc (φ n) x hx
    exact absurd hi (not_le.2 (hn i))
  · intro G' hG' r hr hcov
    exact csInf_le (coverRadii_bdd _) ⟨hr, G', hG', fun x hx => hcov x hx⟩

/-- The eight symmetries of the square: optional coordinate swap, then
    optional reflections x ↦ 1 - x and y ↦ 1 - y. -/
def symm (b : Bool × Bool × Bool) (p : RealPoint) : RealPoint :=
  ((if b.2.1 then 1 - (if b.1 then p.2 else p.1) else (if b.1 then p.2 else p.1)),
   (if b.2.2 then 1 - (if b.1 then p.1 else p.2) else (if b.1 then p.1 else p.2)))

def symmInv (b : Bool × Bool × Bool) (x : RealPoint) : RealPoint :=
  if b.1 then ((if b.2.2 then 1 - x.2 else x.2), (if b.2.1 then 1 - x.1 else x.1))
  else ((if b.2.1 then 1 - x.1 else x.1), (if b.2.2 then 1 - x.2 else x.2))

theorem symm_sqDist (b : Bool × Bool × Bool) (p q : RealPoint) :
    sqDist (symm b p) (symm b q) = sqDist p q := by
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [symm, sqDist] <;> ring

theorem symm_square (b : Bool × Bool × Bool) (p : RealPoint) (h : inUnitSquare p) :
    inUnitSquare (symm b p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [symm, inUnitSquare] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem symmInv_square (b : Bool × Bool × Bool) (x : RealPoint) (h : inUnitSquare x) :
    inUnitSquare (symmInv b x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [symmInv, inUnitSquare] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem symm_symmInv (b : Bool × Bool × Bool) (x : RealPoint) :
    symm b (symmInv b x) = x := by
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [symm, symmInv]

/-- Coverings are invariant under symmetries of the square and relabeling. -/
theorem cover_transfer (b : Bool × Bool × Bool) (π : Equiv.Perm (Fin 6))
    (F : Fin 6 → RealPoint) (r : ℝ)
    (hF : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ r ^ 2) :
    ∀ x : RealPoint, inUnitSquare x →
      ∃ i : Fin 6, sqDist x (symm b (F (π i))) ≤ r ^ 2 := by
  intro x hx
  obtain ⟨i, hi⟩ := hF (symmInv b x) (symmInv_square b x hx)
  refine ⟨π.symm i, ?_⟩
  rw [Equiv.apply_symm_apply, ← symm_symmInv b x, symm_sqDist]
  exact hi

/-- GEOMETRIC LOCALIZATION at threshold Rt: every square-feasible six-disk
    covering of the closed unit square with radius at most Rt is, after a
    symmetry of the square and a relabeling, inside the robust boxes. -/
def LocAt (Rt : ℝ) : Prop :=
  ∀ F : Fin 6 → RealPoint, (∀ i, inUnitSquare (F i)) → ∀ r : ℝ, 0 ≤ r → r ≤ Rt →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ r ^ 2) →
    ∃ b : Bool × Bool × Bool, ∃ π : Equiv.Perm (Fin 6),
      ∀ i, inRect (msBox i) (symm b (F (π i)))

/-- REDUCTION: localization at any threshold Rt that is itself an explicit
    covering radius implies `MSOptimumHyp` (no literature input). -/
theorem hyp_of_loc (Rt : ℝ) (G0 : Fin 6 → RealPoint) (hG0 : ∀ i, inUnitSquare (G0 i))
    (hRt : 0 ≤ Rt)
    (hcov0 : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G0 i) ≤ Rt ^ 2)
    (hL : LocAt Rt) : MSOptimumHyp := by
  obtain ⟨F, hFQ, hR0, hFc, hlow⟩ := exists_optimal_cover
  have hle : rho6 unitSquare ≤ Rt := hlow G0 hG0 Rt hRt hcov0
  obtain ⟨b, π, hbox⟩ := hL F hFQ _ hR0 hle hFc
  exact ⟨fun i => symm b (F (π i)), hbox, rho6 unitSquare, hR0,
    cover_transfer b π F _ hFc, hlow⟩

/-- UNCONDITIONAL REDUCTION OF THE p = 6 DICHOTOMY: localization at an
    explicit covering radius implies finite non-attainment. -/
theorem p6_nonattain_of_loc (Rt : ℝ) (G0 : Fin 6 → RealPoint)
    (hG0 : ∀ i, inUnitSquare (G0 i)) (hRt : 0 ≤ Rt)
    (hcov0 : ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G0 i) ≤ Rt ^ 2)
    (hL : LocAt Rt) :
    ∀ V : Set RealPoint, V.Finite → V ⊆ unitSquare → rho6 V < rho6 unitSquare :=
  p6_nonattain (hyp_of_loc Rt G0 hG0 hRt hcov0 hL)

/-! ## Part VII: tight explicit covering at Rt = 0.298727083 (unconditional)

Twelve-digit rational Melissen--Schuur centers; strict-only quadtree with
898 leaves (depth 25), checked by kernel evaluation. -/

def msCenterHi : Fin 6 → ℚ × ℚ :=
  ![((28328988727/200000000000 : ℚ), (736989415317/1000000000000 : ℚ)),
    ((459782702529/1000000000000 : ℚ), (379492589569/500000000000 : ℚ)),
    ((818137758893/1000000000000 : ℚ), (763010584683/1000000000000 : ℚ)),
    ((171671011273/200000000000 : ℚ), (263010584683/1000000000000 : ℚ)),
    ((540217297471/1000000000000 : ℚ), (120507410431/500000000000 : ℚ)),
    ((181862241107/1000000000000 : ℚ), (236989415317/1000000000000 : ℚ))]

/-- 0.298727083, about 2.08e-8 above the Melissen--Schuur radius. -/
def Rt : ℚ := 298727083 / 1000000000

def ptDataHi : CertData :=
  { msData with
    box := fun i => ⟨(msCenterHi i).1, (msCenterHi i).1, (msCenterHi i).2, (msCenterHi i).2⟩
    r2lo := Rt ^ 2 }

def coverTreeHi : QT :=
  (.N (.N (.S 5) (.N (.N (.S 5) (.N (.S 5) (.N (.S 5) (.N (.N (.S 5) (.N (.N (.N (.N (.S 5) (.N
  (.S 5) (.N (.S 5) (.N (.N (.S 5) (.N (.N (.N (.N (.N (.S 5) (.N (.S 5) (.S 4) (.S 4) (.S 4))
  (.S 5) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)
  (.S 4)) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S
  4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S 4) (.S 4) (.S
  4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5) (.N
  (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.N (.S 5)
  (.S 5) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N
  (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.S 0) (.S 0)) (.S 0) (.S 0) (.S 0))
  (.S 0)) (.S 5)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S
  0)) (.S 0)) (.S 5)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0)
  (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0) (.S 0) (.S 0)) (.S 0)) (.S 5)) (.S 5)) (.N (.S 5)
  (.S 4) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.N (.S 4) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5)
  (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.N (.S 5)
  (.S 5) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5)
  (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5)
  (.S 1))) (.N (.S 5) (.N (.S 5) (.S 4) (.N (.S 5) (.N (.S 5) (.S 4) (.S 5) (.N (.S 5) (.S 4)
  (.S 5) (.N (.S 5) (.S 4) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.N (.S
  5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)))) (.N (.N (.S 4) (.S 4) (.S 5) (.S 4)) (.S 4) (.N (.N
  (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5)
  (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1))) (.N (.S 5) (.S 1) (.S 1) (.S 1))
  (.S 1)) (.S 1) (.S 1))) (.N (.N (.S 4) (.S 4) (.N (.S 5) (.S 4) (.S 5) (.N (.S 4) (.S 4) (.N
  (.S 5) (.S 4) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1))) (.N
  (.S 5) (.N (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.S 4)
  (.S 4) (.N (.N (.N (.S 4) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1))
  (.S 1))) (.S 4))) (.S 4)) (.S 4) (.N (.N (.N (.N (.S 5) (.S 5) (.S 5) (.S 1)) (.N (.S 5) (.N
  (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1)
  (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)) (.N (.S 4) (.S 1) (.S 1) (.S
  1)))))) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1)) (.N (.N (.S 5) (.S 5) (.N
  (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1)) (.N (.N (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1)
  (.S 1)) (.N (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1))
  (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.S 5)
  (.S 1)) (.N (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1)) (.N
  (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1))) (.N (.S 4) (.S 4) (.N (.N (.S
  4) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)))) (.N (.S 4) (.S 4) (.N
  (.S 4) (.S 4) (.N (.S 4) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 4)))) (.N (.N (.S 4) (.N (.S 4) (.N
  (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.N (.S
  4) (.N (.N (.N (.S 4) (.N (.N (.S 4) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S
  3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3)
  (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S
  3) (.S 3)) (.S 4) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 4) (.S 3)) (.S 3) (.N (.S
  4) (.S 3) (.S 4) (.N (.S 3) (.S 3) (.S 4) (.S 3))) (.S 3)) (.N (.S 0) (.N (.N (.S 0) (.S 1)
  (.S 0) (.S 0)) (.S 1) (.S 0) (.S 1)) (.S 0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 1) (.N (.S 0) (.S
  0) (.S 0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N
  (.S 0) (.S 1) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0)
  (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S
  0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.S 1))) (.S 1)))) (.S 1))) (.S 1)) (.S 1)) (.S 1))
  (.S 1))) (.S 1)) (.S 1)) (.S 1))) (.S 1)) (.S 1))) (.N (.N (.N (.S 1) (.N (.S 1) (.N (.S 4)
  (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.N (.N (.N (.S 4) (.S 4) (.N (.S 1) (.N
  (.S 4) (.S 4) (.S 1) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.S 1) (.S 1)) (.N (.N (.S 4) (.N (.S
  4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 2) (.S 2))) (.N (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S
  4) (.N (.S 4) (.S 4) (.S 4) (.S 2)) (.S 2)) (.N (.S 4) (.S 2) (.S 2) (.S 2))) (.N (.N (.S 4)
  (.S 4) (.S 1) (.S 1)) (.N (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N (.S
  4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.S 2)))) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 2)
  (.S 2)) (.S 2))) (.N (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))) (.N (.S 4) (.N
  (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.N (.N (.N (.N (.S 4) (.S 4) (.S 1) (.S 1))
  (.N (.S 4) (.S 4) (.N (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S
  4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N
  (.S 4) (.S 2) (.S 2) (.S 2))))) (.S 1) (.N (.S 1) (.N (.N (.S 1) (.N (.N (.S 4) (.N (.S 4) (.S
  4) (.S 1) (.N (.S 4) (.S 4) (.S 1) (.N (.S 4) (.S 4) (.S 1) (.S 1)))) (.S 1) (.S 1)) (.N (.N
  (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N (.N (.S
  4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.S 1) (.S 2)) (.S 1) (.S 1))
  (.S 2) (.S 1) (.S 2)) (.S 1) (.S 1))) (.N (.N (.S 4) (.S 4) (.N (.S 4) (.N (.S 4) (.S 4) (.S
  2) (.S 2)) (.N (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N (.N
  (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 1) (.N (.S 1) (.S 2)
  (.S 1) (.S 1))) (.N (.N (.N (.S 4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2) (.S
  2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 1) (.S 2)) (.S 2) (.S 1) (.S 2)) (.S 2) (.S 1) (.S 2))
  (.S 2)) (.S 1) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2))) (.N
  (.N (.S 4) (.S 4) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 4)
  (.N (.S 4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 4) (.S
  2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.S 1)) (.S 2)) (.S
  2) (.S 2) (.S 2)) (.S 1) (.S 2)) (.N (.S 2) (.N (.S 2) (.N (.S 3) (.N (.S 3) (.S 3) (.S 2) (.N
  (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2)
  (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2)
  (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 2) (.N (.S 3)
  (.S 3) (.S 2) (.N (.S 2) (.S 3) (.S 2) (.S 2))) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 2) (.S 2)))
  (.S 2) (.S 2))) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S
  2)))) (.S 2) (.S 2)) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.N (.S 1) (.S 2)
  (.N (.S 1) (.S 2) (.N (.S 1) (.S 2) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.N (.S 1) (.S
  1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 2) (.N (.S 1) (.S
  2) (.N (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N
  (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 2) (.N
  (.S 1) (.S 1) (.S 1) (.S 2)) (.S 2)))))) (.S 2))) (.S 2)) (.S 2)) (.S 2))))) (.S 2))) (.S 2))
  (.S 2)) (.S 2))) (.S 2)))

theorem coverTreeHi_ok : check ptDataHi coverTreeHi unitRect = true := by decide +kernel

theorem coverTreeHi_noC : noC coverTreeHi = true := by decide +kernel

noncomputable def msPointHi (i : Fin 6) : RealPoint :=
  (((msCenterHi i).1 : ℝ), ((msCenterHi i).2 : ℝ))

theorem msPointHi_in_square : ∀ i, inUnitSquare (msPointHi i) := by
  intro i
  fin_cases i <;> simp [msPointHi, msCenterHi, inUnitSquare] <;> norm_num

/-- TIGHT AREA UPPER BOUND (unconditional): an explicit rational configuration
    covers the closed unit square with six closed disks of radius 0.298727083. -/
theorem area_cover_Rt :
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (msPointHi i) ≤ (Rt : ℝ) ^ 2 := by
  have hF : BoxesHold ptDataHi msPointHi := by
    intro i
    simp only [inRect, ptDataHi, msPointHi]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  intro x hx
  obtain ⟨i, hi⟩ := tree_cover ptDataHi coverTreeHi coverTreeHi_ok coverTreeHi_noC msPointHi hF x hx
  refine ⟨i, ?_⟩
  have : ((ptDataHi.r2lo : ℚ) : ℝ) = (Rt : ℝ) ^ 2 := by
    simp only [ptDataHi]
    push_cast
    rfl
  linarith

/-- Consequently R6* = rho6 Q ≤ 0.298727083. -/
theorem rho6_square_le_Rt : rho6 unitSquare ≤ (Rt : ℝ) := by
  have h0 : (0 : ℝ) ≤ Rt := by simp only [Rt]; norm_num
  exact csInf_le (coverRadii_bdd _) ⟨h0, msPointHi, msPointHi_in_square, fun x hx => area_cover_Rt x hx⟩

/-! ## Part VIII: tighter explicit covering at Rt2 = 0.298727065 (unconditional)

Same twelve-digit centers `msCenterHi`; strict-only quadtree with 1030 leaves
(depth 28).  Rt2 is about 2.76e-9 above the Melissen--Schuur radius, which is
tight enough for the local certificate of `P6Local` to place any covering of
radius at most Rt2 inside the robust boxes `msBox`. -/

/-- 0.298727065, about 2.76e-9 above the Melissen--Schuur radius. -/
def Rt2 : ℚ := 298727065 / 1000000000

def ptDataH2 : CertData := { ptDataHi with r2lo := Rt2 ^ 2 }

def coverTreeH2 : QT :=
  (.N (.N (.S 5) (.N (.N (.S 5) (.N (.S 5) (.N (.S 5) (.N (.N (.S 5) (.N (.N (.N (.N (.S 5) (.N
  (.S 5) (.N (.S 5) (.N (.N (.S 5) (.N (.N (.N (.N (.N (.S 5) (.N (.S 5) (.N (.N (.N (.N (.S 5)
  (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4)
  (.S 4)) (.S 5) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S
  4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S 5) (.S 4)) (.S 5)
  (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4) (.S 4)) (.S 4) (.S 4)) (.S
  4) (.S 4) (.S 4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 5) (.S 4)) (.S 4) (.S 5) (.S 4)) (.N (.S
  5) (.S 5) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5)
  (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.N
  (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S 5) (.N (.N (.S 5) (.S
  5) (.S 0) (.S 0)) (.S 0) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5)) (.S 5)
  (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5)) (.S
  5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5) (.S 0) (.S 0)) (.S 0)) (.S 5)
  (.S 0) (.S 0)) (.S 0) (.S 0) (.S 0)) (.S 0)) (.S 5)) (.S 5)) (.N (.S 5) (.S 4) (.N (.S 5) (.S
  5) (.S 5) (.N (.S 5) (.N (.S 4) (.S 4) (.S 5) (.S 4)) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S
  5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))
  (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S
  5) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.S 1))) (.N (.S 5)
  (.N (.S 5) (.S 4) (.N (.S 5) (.N (.S 5) (.S 4) (.S 5) (.N (.S 5) (.S 4) (.S 5) (.N (.S 5) (.S
  4) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S
  1)) (.S 1) (.S 1)))) (.N (.N (.S 4) (.S 4) (.S 5) (.S 4)) (.S 4) (.N (.N (.S 5) (.S 5) (.N (.S
  5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.N (.S 5) (.S 5) (.S
  5) (.N (.S 5) (.S 1) (.S 1) (.S 1))) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)))
  (.N (.N (.S 4) (.S 4) (.N (.S 5) (.S 4) (.S 5) (.N (.S 4) (.S 4) (.N (.S 5) (.S 4) (.N (.S 5)
  (.S 5) (.N (.S 5) (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.N (.S 5) (.S 5) (.S 5)
  (.N (.S 5) (.S 5) (.S 1) (.S 1))) (.N (.S 5) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S
  1)) (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1))) (.N (.S 5) (.S 1) (.S 1) (.S
  1)) (.S 1)) (.S 1) (.S 1))) (.N (.S 4) (.S 4) (.N (.N (.N (.N (.S 5) (.S 4) (.N (.S 5) (.N (.S
  4) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1)) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1))
  (.S 1) (.S 1) (.S 1)) (.S 1))) (.S 4))) (.S 4)) (.S 4) (.N (.N (.N (.N (.S 5) (.S 5) (.S 5)
  (.S 1)) (.N (.S 5) (.N (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1))
  (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)) (.N (.S 4)
  (.S 1) (.S 1) (.S 1)))))) (.N (.S 5) (.S 5) (.N (.S 5) (.S 5) (.S 1) (.S 1)) (.S 1)) (.N (.N
  (.S 5) (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1)) (.N (.N (.S 5) (.N (.S 5) (.S 5) (.S 1)
  (.S 1)) (.S 1) (.S 1)) (.N (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)
  (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1))) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.N (.N (.S 5)
  (.S 5) (.S 5) (.S 1)) (.N (.S 5) (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S
  1)) (.S 1)) (.N (.N (.S 5) (.S 1) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1))) (.N (.S 4) (.S
  4) (.N (.N (.S 4) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 1) (.S 1)))) (.N (.S
  4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 1) (.S 1) (.S 1)) (.S 1)) (.S 4)))) (.N (.N (.S 4)
  (.N (.S 4) (.N (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.N (.S 4) (.N (.S 4) (.N (.S 4) (.N (.S
  4) (.N (.N (.S 4) (.N (.N (.N (.S 4) (.N (.N (.S 4) (.N (.N (.N (.N (.N (.N (.S 4) (.N (.S 4)
  (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)
  (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S
  3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3) (.S 3))
  (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 3) (.S
  3)) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 3) (.S 3) (.S 3)) (.S 4) (.S 3)) (.S 4) (.S 3)) (.S 3)
  (.N (.S 4) (.S 3) (.S 4) (.N (.S 3) (.S 3) (.S 4) (.S 3))) (.S 3)) (.N (.S 0) (.N (.N (.S 0)
  (.S 1) (.S 0) (.S 0)) (.S 1) (.S 0) (.S 1)) (.S 0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 1) (.N (.S
  0) (.S 0) (.S 0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S
  0) (.N (.S 0) (.S 1) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0)
  (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0)
  (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0)
  (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0) (.S 0) (.N (.S 0) (.S 0)
  (.N (.S 0) (.S 0) (.S 0) (.S 1)) (.S 1))))))) (.S 1))) (.S 1)))) (.S 1))) (.S 1)) (.S 1)) (.S
  1)) (.S 1))) (.S 1)) (.S 1)) (.S 1))) (.S 1)) (.S 1))) (.N (.N (.N (.S 1) (.N (.S 1) (.N (.S
  4) (.S 4) (.S 1) (.S 1)) (.S 1) (.S 1)) (.S 1) (.S 1)) (.N (.N (.N (.S 4) (.S 4) (.N (.S 1)
  (.N (.S 4) (.S 4) (.S 1) (.N (.S 4) (.S 4) (.S 1) (.S 1))) (.S 1) (.S 1)) (.N (.N (.S 4) (.N
  (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 2) (.S 2))) (.N (.S 4) (.N (.S 4) (.S 4) (.N (.S 4)
  (.S 4) (.N (.S 4) (.S 4) (.S 4) (.S 2)) (.S 2)) (.N (.S 4) (.S 2) (.S 2) (.S 2))) (.N (.N (.S
  4) (.S 4) (.S 1) (.S 1)) (.N (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N
  (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.S 2)))) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4)
  (.S 2) (.S 2)) (.S 2))) (.N (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))) (.N (.S 4)
  (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.N (.N (.N (.N (.S 4) (.S 4) (.S 1) (.S
  1)) (.N (.S 4) (.S 4) (.N (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 4) (.N (.S 4)
  (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 2) (.S 2)) (.S 2)) (.S 2))
  (.N (.S 4) (.S 2) (.S 2) (.S 2))))) (.S 1) (.N (.S 1) (.N (.N (.S 1) (.N (.N (.S 4) (.N (.S 4)
  (.S 4) (.S 4) (.N (.S 4) (.S 4) (.S 1) (.N (.S 4) (.S 4) (.S 1) (.N (.S 4) (.N (.S 4) (.S 4)
  (.N (.S 1) (.S 2) (.S 1) (.S 1)) (.S 2)) (.S 1) (.S 2))))) (.S 1) (.S 1)) (.N (.N (.S 4) (.S
  4) (.N (.S 4) (.N (.S 4) (.S 4) (.S 4) (.S 2)) (.N (.N (.S 4) (.S 4) (.S 4) (.N (.S 4) (.S 2)
  (.S 2) (.S 2))) (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 2)
  (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S
  2)) (.S 2) (.S 2)) (.S 1) (.S 2)) (.S 1) (.S 1)) (.S 2) (.S 1) (.S 2)) (.S 1) (.S 1))) (.N (.N
  (.S 4) (.S 4) (.N (.S 4) (.N (.S 4) (.S 4) (.S 2) (.S 2)) (.N (.N (.S 4) (.S 4) (.S 2) (.S 2))
  (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S
  2)) (.S 2) (.S 2))) (.S 1) (.N (.S 1) (.S 2) (.S 1) (.S 1))) (.N (.N (.N (.S 4) (.S 4) (.N (.S
  4) (.S 2) (.S 2) (.S 2)) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 1) (.S 2))
  (.S 2) (.S 1) (.S 2)) (.S 2) (.S 1) (.S 2)) (.S 2)) (.S 1) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S
  2) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 4) (.S 2) (.S 2)) (.S 2) (.S 2)
  (.S 2)) (.S 2) (.S 2))) (.N (.N (.S 4) (.S 4) (.N (.S 4) (.S 4) (.N (.S 4) (.S 2) (.S 2) (.S
  2)) (.S 2)) (.S 2)) (.N (.N (.S 4) (.S 4) (.S 2) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 2) (.S 2))
  (.N (.S 1) (.S 2) (.S 1) (.S 1)) (.S 2)) (.S 2) (.S 2) (.S 2)) (.S 1) (.S 2)) (.N (.S 2) (.N
  (.S 2) (.N (.S 3) (.N (.S 3) (.S 3) (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S
  3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2)
  (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3)
  (.S 3) (.S 2) (.N (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S 2) (.N (.S 2) (.N (.S 3) (.S 3) (.S
  2) (.N (.S 3) (.S 3) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 2) (.S
  2))) (.S 2) (.S 2))) (.S 2) (.S 2)) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S 2))) (.S 2) (.S
  2)))) (.S 2) (.S 2)) (.S 2) (.S 2)) (.S 2) (.S 2)) (.N (.S 1) (.S 2) (.S 1) (.N (.S 1) (.S 2)
  (.N (.S 1) (.S 2) (.N (.S 1) (.S 2) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.N (.S 1) (.S
  1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 2) (.N (.S 1) (.S
  2) (.N (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N
  (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 2) (.N
  (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N (.S 1) (.S 1) (.S 1) (.N
  (.S 1) (.S 1) (.S 1) (.S 2))))) (.S 2)) (.S 2)))))) (.S 2))) (.S 2)) (.S 2)) (.S 2))))) (.S
  2))) (.S 2)) (.S 2)) (.S 2))) (.S 2)))

theorem coverTreeH2_ok : check ptDataH2 coverTreeH2 unitRect = true := by decide +kernel

theorem coverTreeH2_noC : noC coverTreeH2 = true := by decide +kernel

/-- TIGHT AREA UPPER BOUND (unconditional): an explicit rational configuration
    covers the closed unit square with six closed disks of radius 0.298727065. -/
theorem area_cover_Rt2 :
    ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (msPointHi i) ≤ (Rt2 : ℝ) ^ 2 := by
  have hF : BoxesHold ptDataH2 msPointHi := by
    intro i
    simp only [inRect, ptDataH2, ptDataHi, msPointHi]
    exact ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
  intro x hx
  obtain ⟨i, hi⟩ := tree_cover ptDataH2 coverTreeH2 coverTreeH2_ok coverTreeH2_noC msPointHi hF x hx
  refine ⟨i, ?_⟩
  have : ((ptDataH2.r2lo : ℚ) : ℝ) = (Rt2 : ℝ) ^ 2 := by
    simp only [ptDataH2]
    push_cast
    rfl
  linarith

/-- Consequently R6* = rho6 Q ≤ 0.298727065. -/
theorem rho6_square_le_Rt2 : rho6 unitSquare ≤ (Rt2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Rt2 := by simp only [Rt2]; norm_num
  exact csInf_le (coverRadii_bdd _) ⟨h0, msPointHi, msPointHi_in_square, fun x hx => area_cover_Rt2 x hx⟩

#print axioms maxSq_sound
#print axioms minSq_sound
#print axioms minDot_sound
#print axioms check_sound
#print axioms contact_leaf_real
#print axioms escape_contradiction
#print axioms move_improves
#print axioms improvable_nonattain
#print axioms robust_improvable
#print axioms robust_nonattain
#print axioms point_forces_lo
#print axioms tree_cover
#print axioms msTree_ok
#print axioms coverTree_ok
#print axioms area_cover_Rhi
#print axioms ms_robust
#print axioms ms_robust_nonvacuous
#print axioms p6_nonattain_at_opt
#print axioms p6_nonattain
#print axioms p6_attain_refutes
#print axioms exists_optimal_cover
#print axioms cover_transfer
#print axioms hyp_of_loc
#print axioms p6_nonattain_of_loc
#print axioms coverTreeHi_ok
#print axioms area_cover_Rt
#print axioms rho6_square_le_Rt
#print axioms coverTreeH2_ok
#print axioms area_cover_Rt2
#print axioms rho6_square_le_Rt2

end P6R
