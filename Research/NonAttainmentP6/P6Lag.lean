import Mathlib

/-!
# P6Lag: Lagrangian box leaves with linearly moving witnesses

Component of B5.  This file proves the soundness of a new exclusion test for
configuration boxes (the Lagrangian box leaf), intended for the global
localization branch-and-bound.  The kernel-evaluated checker is `leafF`;
its soundness is `leafF_sound`.

Setting.  A configuration `G : Fin 6 → ℝ × ℝ` lies in a box with center
`cen` and half-widths `w` (all coordinates measured in a common unit; the
integer encoding is introduced later).  Write `d i` for the displacement of
coordinate `i` from the center, so `|d i| ≤ w i`.

For a *contact* we use a witness point that moves linearly with `d`.  Every
point of the unit square must be covered, so the witness is covered by some
facility `m`, and the squared distance to `m` is a square of an affine
function of `d`, hence at least its linearization.  Weighted combinations of
such linear lower bounds, with weights chosen by the (untrusted) generator,
bound the squared covering radius from below on the whole box.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P6G

/-! ## Linear interval bound -/

/-- A linear form over a symmetric box is at least minus its absolute-weighted
    half-widths. -/
theorem lin_lower {n : ℕ} (g : Fin n → ℝ) (d w : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ w i) :
    -(∑ i, |g i| * w i) ≤ ∑ i, g i * d i := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |g i * d i| ≤ |g i| * w i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
  have h2 := neg_abs_le (g i * d i)
  linarith

theorem lin_upper {n : ℕ} (g : Fin n → ℝ) (d w : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ w i) :
    ∑ i, g i * d i ≤ ∑ i, |g i| * w i := by
  apply Finset.sum_le_sum
  intro i _
  have h1 : |g i * d i| ≤ |g i| * w i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
  exact le_trans (le_abs_self _) h1

/-! ## Squares of affine functions dominate their linearization -/

/-- `(a + l)² ≥ a² + 2 a l`. -/
theorem sq_affine_ge (a l : ℝ) : a ^ 2 + 2 * a * l ≤ (a + l) ^ 2 := by
  nlinarith [sq_nonneg l]

/-- Lower bound on |a + l| from a bound on |l|. -/
theorem abs_affine_ge (a l W : ℝ) (hl : |l| ≤ W) : |a| - W ≤ |a + l| := by
  have := abs_sub_abs_le_abs_sub a (-l)
  simp only [sub_neg_eq_add, abs_neg] at this
  linarith

/-- Squared lower bound: if `max 0 (|a| - W) = gap` then `gap² ≤ (a + l)²`. -/
theorem sq_affine_gap (a l W : ℝ) (hl : |l| ≤ W) :
    (max 0 (|a| - W)) ^ 2 ≤ (a + l) ^ 2 := by
  have h := abs_affine_ge a l W hl
  rcases le_total (|a| - W) 0 with h0 | h0
  · rw [max_eq_left h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; exact sq_nonneg _
  · rw [max_eq_right h0]
    have : (|a| - W) ^ 2 ≤ |a + l| ^ 2 := pow_le_pow_left₀ h0 h 2
    rwa [sq_abs] at this

/-! ## One contact: per-facility lower bounds

For facility `m`, the scaled error vector of the witness is
`e c = α c + Σ i, Λ c i * d i` (`c ∈ {0,1}`), and the scaled squared distance
is `Σ c, (e c)²`.  Its linearization is
`C + Σ i, g i * d i` with `C = Σ c, (α c)²`, `g i = 2 Σ c, α c * Λ c i`. -/

/-- The linearization of a sum of two affine squares is a lower bound. -/
theorem two_sq_lin (α : Fin 2 → ℝ) (Λ : Fin 2 → Fin 12 → ℝ) (d : Fin 12 → ℝ) :
    (α 0 ^ 2 + α 1 ^ 2) + ∑ i, (2 * (α 0 * Λ 0 i + α 1 * Λ 1 i)) * d i ≤
      (α 0 + ∑ i, Λ 0 i * d i) ^ 2 + (α 1 + ∑ i, Λ 1 i * d i) ^ 2 := by
  have e : ∑ i, (2 * (α 0 * Λ 0 i + α 1 * Λ 1 i)) * d i =
      2 * α 0 * (∑ i, Λ 0 i * d i) + 2 * α 1 * (∑ i, Λ 1 i * d i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  nlinarith [sq_affine_ge (α 0) (∑ i, Λ 0 i * d i), sq_affine_ge (α 1) (∑ i, Λ 1 i * d i)]

/-! ## One contact: the abstract per-contact bound

Data for facility `m`: `α m c` and `Λ m c i`, describing the scaled error
`e m c = α m c + Σ i, Λ m c i * d i`.  Derived quantities: -/

def Cf (α : Fin 6 → Fin 2 → ℝ) (m : Fin 6) : ℝ := α m 0 ^ 2 + α m 1 ^ 2

def gf (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (m : Fin 6) (i : Fin 12) : ℝ :=
  2 * (α m 0 * Λ m 0 i + α m 1 * Λ m 1 i)

def errf (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (d : Fin 12 → ℝ)
    (m : Fin 6) (c : Fin 2) : ℝ :=
  α m c + ∑ i, Λ m c i * d i

/-- The gap lower bound for |e m c| over the box. -/
def gapf (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (w : Fin 12 → ℝ)
    (m : Fin 6) (c : Fin 2) : ℝ :=
  max 0 (|α m c| - ∑ i, |Λ m c i| * w i)

theorem lin_le_sq (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (d : Fin 12 → ℝ)
    (m : Fin 6) :
    Cf α m + ∑ i, gf α Λ m i * d i ≤ errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 := by
  have := two_sq_lin (α m) (Λ m) d
  simpa [Cf, gf, errf] using this

theorem gap_le_sq (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (d w : Fin 12 → ℝ)
    (hd : ∀ i, |d i| ≤ w i) (m : Fin 6) :
    gapf α Λ w m 0 ^ 2 + gapf α Λ w m 1 ^ 2 ≤ errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 := by
  have hc : ∀ c, gapf α Λ w m c ^ 2 ≤ errf α Λ d m c ^ 2 := by
    intro c
    have hl : |∑ i, Λ m c i * d i| ≤ ∑ i, |Λ m c i| * w i := by
      rw [abs_le]
      constructor
      · exact lin_lower (Λ m c) d w hd
      · exact lin_upper (Λ m c) d w hd
    exact sq_affine_gap (α m c) (∑ i, Λ m c i * d i) _ hl
  linarith [hc 0, hc 1]

/-- Per-facility admissibility: facility `m` cannot undercut the owner's
    linearization by more than `Δ` anywhere in the box. -/
def FacOK (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ) (w : Fin 12 → ℝ)
    (o m : Fin 6) (Δ : ℝ) : Prop :=
  (Cf α o - Cf α m + ∑ i, |gf α Λ o i - gf α Λ m i| * w i ≤ Δ) ∨
  (Cf α o + ∑ i, |gf α Λ o i| * w i ≤ gapf α Λ w m 0 ^ 2 + gapf α Λ w m 1 ^ 2)

/-- PER-CONTACT BOUND.  If the witness is covered by some facility at
    squared scaled distance at most `Q`, the owner's linearization minus `Δ`
    is at most `Q`. -/
theorem contact_bound (α : Fin 6 → Fin 2 → ℝ) (Λ : Fin 6 → Fin 2 → Fin 12 → ℝ)
    (d w : Fin 12 → ℝ) (hd : ∀ i, |d i| ≤ w i) (o : Fin 6) (Δ Q : ℝ) (hΔ : 0 ≤ Δ)
    (hok : ∀ m, m ≠ o → FacOK α Λ w o m Δ)
    (hcov : ∃ m, errf α Λ d m 0 ^ 2 + errf α Λ d m 1 ^ 2 ≤ Q) :
    Cf α o + ∑ i, gf α Λ o i * d i - Δ ≤ Q := by
  obtain ⟨m, hm⟩ := hcov
  have hlo := lin_le_sq α Λ d m
  by_cases hmo : m = o
  · subst hmo
    linarith
  · rcases hok m hmo with h | h
    · -- linear comparison
      have key : ∑ i, gf α Λ o i * d i - ∑ i, gf α Λ m i * d i ≤
          ∑ i, |gf α Λ o i - gf α Λ m i| * w i := by
        rw [← Finset.sum_sub_distrib]
        have := lin_upper (fun i => gf α Λ o i - gf α Λ m i) d w hd
        simpa [sub_mul] using this
      linarith
    · have hg := gap_le_sq α Λ d w hd m
      have hu := lin_upper (gf α Λ o) d w hd
      linarith

/-! ## Combining contacts with nonnegative weights -/

/-- If each contact `k` of a list satisfies `C k + Σ g k i * d i - Δ k ≤ Q`,
    then for weights `μ k ≥ 0`:
    `Σ μ k (C k - Δ k) - Σ_i |Σ_k μ k g k i| w i ≤ (Σ μ k) Q`. -/
theorem combine {n : ℕ} (μ C Δ : Fin n → ℝ) (g : Fin n → Fin 12 → ℝ) (d w : Fin 12 → ℝ)
    (hd : ∀ i, |d i| ≤ w i) (Q : ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hk : ∀ k, C k + ∑ i, g k i * d i - Δ k ≤ Q) :
    ∑ k, μ k * (C k - Δ k) - ∑ i, |∑ k, μ k * g k i| * w i ≤ (∑ k, μ k) * Q := by
  have h1 : ∀ k, μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i ≤ μ k * Q := by
    intro k
    have := mul_le_mul_of_nonneg_left (hk k) (hμ k)
    have e : μ k * (C k + ∑ i, g k i * d i - Δ k) =
        μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i := by
      rw [mul_sub, mul_add, Finset.mul_sum]
      have : ∑ i, μ k * (g k i * d i) = ∑ i, (μ k * g k i) * d i := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]; ring
    linarith
  have h2 : ∑ k, (μ k * (C k - Δ k) + ∑ i, (μ k * g k i) * d i) ≤ ∑ k, μ k * Q :=
    Finset.sum_le_sum (fun k _ => h1 k)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h2
  have h3 : ∑ i, ∑ k, (μ k * g k i) * d i = ∑ i, (∑ k, μ k * g k i) * d i := by
    apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
  rw [h3] at h2
  have h4 := lin_lower (fun i => ∑ k, μ k * g k i) d w hd
  have h5 : ∑ k, μ k * Q = (∑ k, μ k) * Q := by rw [Finset.sum_mul]
  linarith

/-! ## Combination over a list (the form used by the checker) -/

theorem combine_list {β : Type} (l : List β) (fμ fC fΔ : β → ℝ) (fg : β → Fin 12 → ℝ)
    (d : Fin 12 → ℝ) (Q : ℝ) (hμ : ∀ x ∈ l, 0 ≤ fμ x)
    (hk : ∀ x ∈ l, fC x + ∑ i, fg x i * d i - fΔ x ≤ Q) :
    (l.map (fun x => fμ x * (fC x - fΔ x))).sum +
        ∑ i, (l.map (fun x => fμ x * fg x i)).sum * d i ≤ (l.map fμ).sum * Q := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx := hk x (by simp)
    have hμx := hμ x (by simp)
    have ht := ih (fun y hy => hμ y (by simp [hy])) (fun y hy => hk y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    have e : ∑ i, (fμ x * fg x i + (t.map (fun y => fμ y * fg y i)).sum) * d i =
        fμ x * ∑ i, fg x i * d i + ∑ i, (t.map (fun y => fμ y * fg y i)).sum * d i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hx hμx
    nlinarith

/-! ## Integer encoding of boxes and configurations (types copied verbatim from P6X) -/

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

def SC : ℕ := 1073741824

structure NRect where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  deriving DecidableEq

def zIn (b : NRect) (p : RealPoint) : Prop :=
  (b.x0 : ℝ) ≤ SC * p.1 ∧ SC * p.1 ≤ (b.x1 : ℝ) ∧
  (b.y0 : ℝ) ≤ SC * p.2 ∧ SC * p.2 ≤ (b.y1 : ℝ)

structure Box6 where
  b0 : NRect
  b1 : NRect
  b2 : NRect
  b3 : NRect
  b4 : NRect
  b5 : NRect
  deriving DecidableEq

def Box6.get (B : Box6) : Fin 6 → NRect
  | ⟨0, _⟩ => B.b0
  | ⟨1, _⟩ => B.b1
  | ⟨2, _⟩ => B.b2
  | ⟨3, _⟩ => B.b3
  | ⟨4, _⟩ => B.b4
  | ⟨_ + 5, _⟩ => B.b5

/-- Facility and component of a coordinate index. -/
def fac (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩
def idx (m : Fin 6) (c : Fin 2) : Fin 12 := ⟨2 * m.val + c.val, by omega⟩

def crd (G : Fin 6 → RealPoint) (i : Fin 12) : ℝ :=
  if i.val % 2 = 0 then (G (fac i)).1 else (G (fac i)).2

def nlo (B : Box6) (i : Fin 12) : ℕ :=
  if i.val % 2 = 0 then (B.get (fac i)).x0 else (B.get (fac i)).y0

def nhi (B : Box6) (i : Fin 12) : ℕ :=
  if i.val % 2 = 0 then (B.get (fac i)).x1 else (B.get (fac i)).y1

/-- Box center and half-width, in units of `1/UU` with `UU = 2 SC`. -/
def UU : ℕ := 2 * SC
def cenN (B : Box6) (i : Fin 12) : ℕ := nlo B i + nhi B i
def wdN (B : Box6) (i : Fin 12) : ℕ := nhi B i - nlo B i

/-- Scale of witness motion coefficients. -/
def SA : ℕ := 1048576

theorem fac_idx (m : Fin 6) (c : Fin 2) : fac (idx m c) = m := by
  apply Fin.ext; simp [fac, idx]; omega

theorem crd_idx (G : Fin 6 → RealPoint) (m : Fin 6) (c : Fin 2) :
    crd G (idx m c) = if c = 0 then (G m).1 else (G m).2 := by
  unfold crd
  rw [fac_idx]
  fin_cases c <;> simp [idx]

theorem disp_bound (B : Box6) (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (i : Fin 12) : |(UU : ℝ) * crd G i - cenN B i| ≤ wdN B i := by
  have h := hG (fac i)
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold crd cenN wdN nlo nhi
  split_ifs with hc
  · have hle : (B.get (fac i)).x0 ≤ (B.get (fac i)).x1 := by exact_mod_cast le_trans h1 h2
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    unfold UU; push_cast
    constructor <;> nlinarith
  · have hle : (B.get (fac i)).y0 ≤ (B.get (fac i)).y1 := by exact_mod_cast le_trans h3 h4
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    unfold UU; push_cast
    constructor <;> nlinarith

/-! ## Integer quantities of one contact

A witness is given by integers `V c` and `A c i`; as a real point it is
`p c = (V c + Σ i, A c i * d i) / (SA * UU)` with `d i = UU * crd G i - cenN B i`.
Nothing about how `V`, `A` were produced matters for soundness. -/

def sum12 (f : Fin 12 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

theorem sum12_eq (f : Fin 12 → ℤ) : sum12 f = ∑ i, f i := by
  simp [sum12, Fin.sum_univ_succ]
  ring

theorem sum12_cast (f : Fin 12 → ℤ) : ((sum12 f : ℤ) : ℝ) = ∑ i, ((f i : ℤ) : ℝ) := by
  rw [sum12_eq]; push_cast; rfl

def alphaZ (V : Fin 2 → ℤ) (B : Box6) (m : Fin 6) (c : Fin 2) : ℤ :=
  V c - (SA : ℤ) * (cenN B (idx m c) : ℤ)

def LamZ (A : Fin 2 → Fin 12 → ℤ) (m : Fin 6) (c : Fin 2) (i : Fin 12) : ℤ :=
  A c i - (if i = idx m c then (SA : ℤ) else 0)

def CZ (V : Fin 2 → ℤ) (B : Box6) (m : Fin 6) : ℤ :=
  alphaZ V B m 0 ^ 2 + alphaZ V B m 1 ^ 2

def gZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (m : Fin 6) (i : Fin 12) : ℤ :=
  2 * (alphaZ V B m 0 * LamZ A m 0 i + alphaZ V B m 1 * LamZ A m 1 i)

def absW (f : Fin 12 → ℤ) (B : Box6) : ℤ := sum12 (fun i => |f i| * (wdN B i : ℤ))

/-- Lower bound for the size of coordinate `c` of the error vector of facility
    `m`, using the shared bound `absW (A c) + SA * wd` (triangle inequality). -/
def gapZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (m : Fin 6) (c : Fin 2) : ℤ :=
  max 0 (|alphaZ V B m c| - (absW (A c) B + (SA : ℤ) * (wdN B (idx m c) : ℤ)))

def farOK (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o m : Fin 6) : Bool :=
  decide (CZ V B o + absW (gZ V A B o) B ≤ gapZ V A B m 0 ^ 2 + gapZ V A B m 1 ^ 2)

def shortZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o m : Fin 6) : ℤ :=
  CZ V B o - CZ V B m + absW (fun i => gZ V A B o i - gZ V A B m i) B

def facD (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o m : Fin 6) : ℤ :=
  if m = o then 0 else if farOK V A B o m then 0 else shortZ V A B o m

def DeltaZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o : Fin 6) : ℤ :=
  max (max (max (facD V A B o 0) (facD V A B o 1)) (max (facD V A B o 2) (facD V A B o 3)))
      (max (facD V A B o 4) (facD V A B o 5))

def inQ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) : Bool :=
  decide (0 ≤ V 0 - absW (A 0) B) && decide (V 0 + absW (A 0) B ≤ (SA : ℤ) * UU) &&
  decide (0 ≤ V 1 - absW (A 1) B) && decide (V 1 + absW (A 1) B ≤ (SA : ℤ) * UU)

theorem facD_le_DeltaZ (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o m : Fin 6) :
    facD V A B o m ≤ DeltaZ V A B o := by
  unfold DeltaZ
  fin_cases m <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    omega

theorem DeltaZ_nonneg (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o : Fin 6) :
    0 ≤ DeltaZ V A B o := by
  have h := facD_le_DeltaZ V A B o o
  simp [facD] at h
  exact h

/-! ## Real witness and the per-contact theorem in integer form -/

noncomputable def dsp (B : Box6) (G : Fin 6 → RealPoint) (i : Fin 12) : ℝ :=
  (UU : ℝ) * crd G i - (cenN B i : ℝ)

noncomputable def witR (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6)
    (G : Fin 6 → RealPoint) : RealPoint :=
  (((V 0 : ℝ) + ∑ i, (A 0 i : ℝ) * dsp B G i) / ((SA : ℝ) * UU),
   ((V 1 : ℝ) + ∑ i, (A 1 i : ℝ) * dsp B G i) / ((SA : ℝ) * UU))

theorem absW_cast (f : Fin 12 → ℤ) (B : Box6) :
    ((absW f B : ℤ) : ℝ) = ∑ i, |((f i : ℤ) : ℝ)| * (wdN B i : ℝ) := by
  unfold absW
  rw [sum12_cast]
  push_cast
  rfl

theorem SAUU_pos : (0 : ℝ) < (SA : ℝ) * UU := by
  unfold SA UU SC; norm_num

theorem witR_in (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (hQ : inQ V A B = true)
    (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m)) :
    inUnitSquare (witR V A B G) := by
  unfold inQ at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hQ
  have hd := disp_bound B G hG
  have hP := SAUU_pos
  have bnd : ∀ c : Fin 2, |∑ i, (A c i : ℝ) * dsp B G i| ≤ ((absW (A c) B : ℤ) : ℝ) := by
    intro c
    rw [absW_cast, abs_le]
    exact ⟨lin_lower (fun i => (A c i : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd,
           lin_upper (fun i => (A c i : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd⟩
  have c0 := abs_le.mp (bnd 0)
  have c1 := abs_le.mp (bnd 1)
  have r1 : (0 : ℝ) ≤ (V 0 : ℝ) - ((absW (A 0) B : ℤ) : ℝ) := by exact_mod_cast h1
  have r2 : (V 0 : ℝ) + ((absW (A 0) B : ℤ) : ℝ) ≤ (SA : ℝ) * UU := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ (V 1 : ℝ) - ((absW (A 1) B : ℤ) : ℝ) := by exact_mod_cast h3
  have r4 : (V 1 : ℝ) + ((absW (A 1) B : ℤ) : ℝ) ≤ (SA : ℝ) * UU := by exact_mod_cast h4
  unfold witR inUnitSquare
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hP.le; linarith
  · rw [div_le_one hP]; linarith
  · apply div_nonneg _ hP.le; linarith
  · rw [div_le_one hP]; linarith

theorem comp_err (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (G : Fin 6 → RealPoint)
    (m : Fin 6) (c : Fin 2) :
    (SA : ℝ) * UU * ((if c = 0 then (witR V A B G).1 else (witR V A B G).2) -
        (if c = 0 then (G m).1 else (G m).2)) =
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m c := by
  have hP := SAUU_pos
  have hcr : (UU : ℝ) * (if c = 0 then (G m).1 else (G m).2) =
      dsp B G (idx m c) + (cenN B (idx m c) : ℝ) := by
    unfold dsp; rw [crd_idx]; ring
  have hsum : ∑ i, ((LamZ A m c i : ℤ) : ℝ) * dsp B G i =
      ∑ i, (A c i : ℝ) * dsp B G i - (SA : ℝ) * dsp B G (idx m c) := by
    unfold LamZ
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp [ite_mul]
  unfold errf alphaZ
  rw [hsum]
  push_cast
  have key : (SA : ℝ) * UU * (if c = 0 then (witR V A B G).1 else (witR V A B G).2) =
      (V c : ℝ) + ∑ i, (A c i : ℝ) * dsp B G i := by
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, ite_true, witR]
      exact mul_div_cancel₀ _ hP.ne'
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, witR]
      exact mul_div_cancel₀ _ hP.ne'
  rw [mul_sub, key]
  have : (SA : ℝ) * UU * (if c = 0 then (G m).1 else (G m).2) =
      (SA : ℝ) * (dsp B G (idx m c) + (cenN B (idx m c) : ℝ)) := by
    rw [mul_assoc, hcr]
  rw [this]
  ring

theorem err_id (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (G : Fin 6 → RealPoint)
    (m : Fin 6) :
    ((SA : ℝ) * UU) ^ 2 * sqDist (witR V A B G) (G m) =
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m 0 ^ 2 +
      errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) (dsp B G) m 1 ^ 2 := by
  rw [← comp_err V A B G m 0, ← comp_err V A B G m 1]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, sqDist]
  ring

theorem lam_absW_le (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (m : Fin 6) (c : Fin 2) :
    ∑ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ) ≤
      (((absW (A c) B + (SA : ℤ) * (wdN B (idx m c) : ℤ)) : ℤ) : ℝ) := by
  rw [Int.cast_add, absW_cast]
  push_cast
  have h : ∀ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ) ≤
      |((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) + (if i = idx m c then (SA : ℝ) * (wdN B i : ℝ) else 0) := by
    intro i
    have hw : (0 : ℝ) ≤ (wdN B i : ℝ) := Nat.cast_nonneg _
    unfold LamZ
    split_ifs with hi
    · push_cast
      have hS : (0 : ℝ) ≤ (SA : ℝ) := Nat.cast_nonneg _
      have h1 : |((A c i : ℤ) : ℝ) - (SA : ℝ)| ≤ |((A c i : ℤ) : ℝ)| + (SA : ℝ) :=
        abs_le.mpr ⟨by linarith [neg_abs_le (((A c i : ℤ) : ℝ))],
                    by linarith [le_abs_self (((A c i : ℤ) : ℝ))]⟩
      nlinarith
    · simp
  calc ∑ i, |((LamZ A m c i : ℤ) : ℝ)| * (wdN B i : ℝ)
      ≤ ∑ i, (|((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) +
          (if i = idx m c then (SA : ℝ) * (wdN B i : ℝ) else 0)) := Finset.sum_le_sum (fun i _ => h i)
    _ = ∑ i, |((A c i : ℤ) : ℝ)| * (wdN B i : ℝ) + (SA : ℝ) * (wdN B (idx m c) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- PER-CONTACT THEOREM (integer form).  For any integer witness data passing
    `inQ`, any configuration in the box that covers the unit square with
    radius r satisfies
    `CZ o + Σ gZ o i * d i - DeltaZ o ≤ (SA UU)² r²`. -/
theorem contact_int (V : Fin 2 → ℤ) (A : Fin 2 → Fin 12 → ℤ) (B : Box6) (o : Fin 6)
    (hQ : inQ V A B = true) (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m)) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (G m) ≤ r ^ 2) :
    (CZ V B o : ℝ) + ∑ i, (gZ V A B o i : ℝ) * dsp B G i - (DeltaZ V A B o : ℝ) ≤
      ((SA : ℝ) * UU) ^ 2 * r ^ 2 := by
  have hd := disp_bound B G hG
  have hC : ∀ m, Cf (fun m c => (alphaZ V B m c : ℝ)) m = (CZ V B m : ℝ) := by
    intro m; simp only [Cf, CZ]; push_cast; ring
  have hg : ∀ m i, gf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ)) m i =
      (gZ V A B m i : ℝ) := by
    intro m i; simp only [gf, gZ]; push_cast; ring
  have hgap : ∀ m c, (gapZ V A B m c : ℝ) ^ 2 ≤ gapf (fun m c => (alphaZ V B m c : ℝ))
      (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) m c ^ 2 := by
    intro m c
    have hl := lam_absW_le A B m c
    have h0 : (0 : ℝ) ≤ (gapZ V A B m c : ℝ) := by
      have : (0 : ℤ) ≤ gapZ V A B m c := le_max_left _ _
      exact_mod_cast this
    have hle : (gapZ V A B m c : ℝ) ≤ gapf (fun m c => (alphaZ V B m c : ℝ))
        (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) m c := by
      simp only [gapf, gapZ]
      rw [Int.cast_max, Int.cast_sub, Int.cast_abs]
      push_cast
      apply max_le_max (le_refl _)
      push_cast at hl
      linarith
    exact pow_le_pow_left₀ h0 hle 2
  have hΔ : (0 : ℝ) ≤ (DeltaZ V A B o : ℝ) := by exact_mod_cast DeltaZ_nonneg V A B o
  have hok : ∀ m, m ≠ o → FacOK (fun m c => (alphaZ V B m c : ℝ))
      (fun m c i => (LamZ A m c i : ℝ)) (fun i => (wdN B i : ℝ)) o m (DeltaZ V A B o : ℝ) := by
    intro m hmo
    unfold FacOK
    by_cases hf : farOK V A B o m = true
    · right
      unfold farOK at hf
      simp only [decide_eq_true_eq] at hf
      have hf' : ((CZ V B o + absW (gZ V A B o) B : ℤ) : ℝ) ≤
          ((gapZ V A B m 0 ^ 2 + gapZ V A B m 1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hf
      push_cast at hf'
      rw [absW_cast] at hf'
      rw [hC]
      simp only [hg]
      have g0 := hgap m 0
      have g1 := hgap m 1
      linarith
    · left
      have h1 : facD V A B o m = shortZ V A B o m := by
        simp [facD, hmo, hf]
      have h2 := facD_le_DeltaZ V A B o m
      rw [h1] at h2
      have h2' : ((shortZ V A B o m : ℤ) : ℝ) ≤ (DeltaZ V A B o : ℝ) := by exact_mod_cast h2
      unfold shortZ at h2'
      push_cast at h2'
      rw [absW_cast] at h2'
      rw [hC, hC]
      simp only [hg]
      push_cast at h2'
      exact h2'
  have hcov' : ∃ m, errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
      (dsp B G) m 0 ^ 2 + errf (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
      (dsp B G) m 1 ^ 2 ≤ ((SA : ℝ) * UU) ^ 2 * r ^ 2 := by
    obtain ⟨m, hm⟩ := hcov (witR V A B G) (witR_in V A B hQ G hG)
    refine ⟨m, ?_⟩
    rw [← err_id]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have h := contact_bound (fun m c => (alphaZ V B m c : ℝ)) (fun m c i => (LamZ A m c i : ℝ))
    (dsp B G) (fun i => (wdN B i : ℝ)) hd o (DeltaZ V A B o : ℝ) _ hΔ hok hcov'
  rw [hC] at h
  simp only [hg] at h
  exact h

/-! ## Contacts, witness computation (untrusted) and the leaf checker -/

/-- A contact: `kind` 0 = corner (`side` 0..3), 1 = point on the horizontal
    side `y = side` equidistant from `fa`,`fb`, 2 = point on the vertical side
    `x = side` equidistant from `fa`,`fb`, 3 = point equidistant from
    `fa`,`fb`,`fc`.  `own` is the facility whose linearization is used and
    `mu` the (generator-chosen) weight. -/
structure Contact where
  kind : ℕ
  fa : Fin 6
  fb : Fin 6
  fc : Fin 6
  side : ℕ
  own : Fin 6
  mu : ℕ

def cz (B : Box6) (m : Fin 6) (c : Fin 2) : ℤ := (cenN B (idx m c) : ℤ)

/-- Sparse coefficient vector with entries at two facilities. -/
def coef2 (a b : Fin 6) (ax ay bx bY : ℤ) (i : Fin 12) : ℤ :=
  (if i = idx a 0 then ax else 0) + (if i = idx a 1 then ay else 0) +
  (if i = idx b 0 then bx else 0) + (if i = idx b 1 then bY else 0)

def coef3 (a b c : Fin 6) (ax ay bx bY cx cy : ℤ) (i : Fin 12) : ℤ :=
  coef2 a b ax ay bx bY i + (if i = idx c 0 then cx else 0) + (if i = idx c 1 then cy else 0)

def zero12 : Fin 12 → ℤ := fun _ => 0

/-- Witness data `(V, A)` of a contact for the box `B` (any values are sound;
    these approximate the vertex at the box center and its Jacobian). -/
def wit (B : Box6) (ct : Contact) : (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ) :=
  let S : ℤ := SA
  let Uz : ℤ := UU
  match ct.kind with
  | 0 =>
    (![S * Uz * ((ct.side % 2 : ℕ) : ℤ), S * Uz * ((ct.side / 2 : ℕ) : ℤ)], fun _ => zero12)
  | 1 =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let Y := Uz * (ct.side : ℤ)
    let num := (xb ^ 2 + (Y - yb) ^ 2) - (xa ^ 2 + (Y - ya) ^ 2)
    let den := 2 * (xb - xa)
    let q := den * (xb - xa)
    (![(S * num) / den, S * Y],
     ![coef2 ct.fa ct.fb ((S * (num - xa * den)) / q) ((S * (Y - ya) * den) / q)
          ((S * (xb * den - num)) / q) ((S * (yb - Y) * den) / q),
       zero12])
  | 2 =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let X := Uz * (ct.side : ℤ)
    let num := (yb ^ 2 + (X - xb) ^ 2) - (ya ^ 2 + (X - xa) ^ 2)
    let den := 2 * (yb - ya)
    let q := den * (yb - ya)
    (![S * X, (S * num) / den],
     ![zero12,
       coef2 ct.fa ct.fb ((S * (X - xa) * den) / q) ((S * (num - ya * den)) / q)
          ((S * (xb - X) * den) / q) ((S * (yb * den - num)) / q)])
  | _ =>
    let xa := cz B ct.fa 0; let ya := cz B ct.fa 1; let xb := cz B ct.fb 0; let yb := cz B ct.fb 1
    let xc := cz B ct.fc 0; let yc := cz B ct.fc 1
    let m11 := xb - xa; let m12 := yb - ya; let m21 := xc - xa; let m22 := yc - ya
    let D := m11 * m22 - m12 * m21
    let R1 := xb ^ 2 + yb ^ 2 - xa ^ 2 - ya ^ 2
    let R2 := xc ^ 2 + yc ^ 2 - xa ^ 2 - ya ^ 2
    let Px := R1 * m22 - R2 * m12          -- p_x = Px / (2D)
    let Py := m11 * R2 - m21 * R1          -- p_y = Py / (2D)
    let D2 := 2 * D
    let E := D2 * D
    -- displacement of each facility from the vertex, scaled by 2D
    let ax := xa * D2 - Px; let ay := ya * D2 - Py
    let bx := xb * D2 - Px; let bY := yb * D2 - Py
    let cx := xc * D2 - Px; let cy := yc * D2 - Py
    (![(S * Px) / D2, (S * Py) / D2],
     ![coef3 ct.fa ct.fb ct.fc ((-(S * (m22 - m12) * ax)) / E) ((-(S * (m22 - m12) * ay)) / E)
          ((S * m22 * bx) / E) ((S * m22 * bY) / E) ((-(S * m12 * cx)) / E) ((-(S * m12 * cy)) / E),
       coef3 ct.fa ct.fb ct.fc ((-(S * (m11 - m21) * ax)) / E) ((-(S * (m11 - m21) * ay)) / E)
          ((-(S * m21 * bx)) / E) ((-(S * m21 * bY)) / E) ((S * m11 * cx) / E) ((S * m11 * cy) / E)])

def ctVal (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (B : Box6) (ct : Contact) : ℤ :=
  (ct.mu : ℤ) * (CZ (W B ct).1 B ct.own - DeltaZ (W B ct).1 (W B ct).2 B ct.own)

def ctG (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (B : Box6) (ct : Contact) (i : Fin 12) : ℤ :=
  (ct.mu : ℤ) * gZ (W B ct).1 (W B ct).2 B ct.own i

def leafG (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (B : Box6) (cs : List Contact) (i : Fin 12) : ℤ := (cs.map (fun ct => ctG W B ct i)).sum

def leafVal (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (B : Box6) (cs : List Contact) : ℤ :=
  (cs.map (ctVal W B)).sum - absW (leafG W B cs) B

def leafMu (cs : List Contact) : ℕ := (cs.map Contact.mu).sum

/-- The leaf test: every witness stays in the square, and the certified
    lower bound for `(Σ mu) (SA UU)² r²` exceeds `(Σ mu) (SA UU)² Tn/Td`. -/
def leafOK (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (Tn Td : ℕ) (B : Box6) (cs : List Contact) : Bool :=
  cs.all (fun ct => inQ (W B ct).1 (W B ct).2 B) &&
  decide ((leafMu cs : ℤ) * ((SA : ℤ) * UU) ^ 2 * Tn < leafVal W B cs * Td)

/-- LEAF SOUNDNESS.  If `leafOK W Tn Td B cs`, no configuration in `B` covers
    the closed unit square with squared radius at most `Tn/Td`. -/
theorem leafOK_sound (W : Box6 → Contact → (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ)) (Tn Td : ℕ) (hTd : 0 < Td) (B : Box6) (cs : List Contact)
    (hok : leafOK W Tn Td B cs = true) (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (r : ℝ) (hr : r ^ 2 ≤ (Tn : ℝ) / Td)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (G m) ≤ r ^ 2) : False := by
  unfold leafOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hQ, hlt⟩ := hok
  have hd := disp_bound B G hG
  set Q : ℝ := ((SA : ℝ) * UU) ^ 2 * r ^ 2 with hQdef
  have hk : ∀ ct ∈ cs, (CZ (W B ct).1 B ct.own : ℝ) +
      ∑ i, (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ) * dsp B G i -
      (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ) ≤ Q := by
    intro ct hct
    exact contact_int (W B ct).1 (W B ct).2 B ct.own (hQ ct hct) G hG r hcov
  have hc := combine_list cs (fun ct => (ct.mu : ℝ)) (fun ct => (CZ (W B ct).1 B ct.own : ℝ))
    (fun ct => (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ))
    (fun ct i => (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ)) (dsp B G) Q
    (fun ct _ => Nat.cast_nonneg _) hk
  -- identify the real sums with the casts of the integer sums
  have e1 : (cs.map (fun ct => (ct.mu : ℝ) * ((CZ (W B ct).1 B ct.own : ℝ) -
      (DeltaZ (W B ct).1 (W B ct).2 B ct.own : ℝ)))).sum = (((cs.map (ctVal W B)).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ct _
    simp [ctVal]
  have e2 : ∀ i, (cs.map (fun ct => (ct.mu : ℝ) * (gZ (W B ct).1 (W B ct).2 B ct.own i : ℝ))).sum =
      ((leafG W B cs i : ℤ) : ℝ) := by
    intro i
    unfold leafG
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ct _
    simp [ctG]
  have e3 : (cs.map (fun ct => (ct.mu : ℝ))).sum = ((leafMu cs : ℕ) : ℝ) := by
    unfold leafMu
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  rw [e1, e3] at hc
  simp only [e2] at hc
  have hl := lin_lower (fun i => ((leafG W B cs i : ℤ) : ℝ)) (dsp B G) (fun i => (wdN B i : ℝ)) hd
  have hv : ((leafVal W B cs : ℤ) : ℝ) ≤ ((leafMu cs : ℕ) : ℝ) * Q := by
    unfold leafVal
    rw [Int.cast_sub, absW_cast]
    linarith
  -- compare with the threshold
  have hTdR : (0 : ℝ) < Td := by exact_mod_cast hTd
  have hlt' : ((leafMu cs : ℤ) : ℝ) * (((SA : ℤ) : ℝ) * ((UU : ℕ) : ℤ)) ^ 2 * ((Tn : ℕ) : ℝ) <
      ((leafVal W B cs : ℤ) : ℝ) * (Td : ℝ) := by exact_mod_cast hlt
  push_cast at hlt'
  have hμ0 : (0 : ℝ) ≤ (leafMu cs : ℝ) := Nat.cast_nonneg _
  have hr' : r ^ 2 * Td ≤ Tn := by rwa [le_div_iff₀ hTdR] at hr
  have hS : (0 : ℝ) ≤ ((SA : ℝ) * UU) ^ 2 := sq_nonneg _
  have h1 : ((leafVal W B cs : ℤ) : ℝ) * Td ≤ (leafMu cs : ℝ) * Q * Td :=
    mul_le_mul_of_nonneg_right hv hTdR.le
  have h2 : (leafMu cs : ℝ) * Q * Td ≤ (leafMu cs : ℝ) * ((SA : ℝ) * UU) ^ 2 * Tn := by
    rw [hQdef]
    have := mul_le_mul_of_nonneg_left hr' (mul_nonneg hμ0 hS)
    nlinarith [this]
  linarith

/-! ## Fast evaluation layer: signed integers as pairs of naturals

The kernel evaluates `Nat` primitives (`Nat.add`, `Nat.mul`, `Nat.sub`,
`Nat.ble`, ...) natively, but `Int` arithmetic only through definitional
unfolding.  The fast checker therefore represents a signed integer by a pair
`(p, n)` standing for `p - n`.  Every operation is proved to agree with the
corresponding operation on `ℤ`. -/

structure SZ where
  p : ℕ
  n : ℕ

namespace SZ

def val (x : SZ) : ℤ := (x.p : ℤ) - (x.n : ℤ)
def ofN (k : ℕ) : SZ := ⟨k, 0⟩
def neg (x : SZ) : SZ := ⟨x.n, x.p⟩
def add (x y : SZ) : SZ := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩
def sub (x y : SZ) : SZ := ⟨Nat.add x.p y.n, Nat.add x.n y.p⟩
def mul (x y : SZ) : SZ :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩
def smul (k : ℕ) (x : SZ) : SZ := ⟨Nat.mul k x.p, Nat.mul k x.n⟩
/-- Normal form (one component zero). -/
def nrm (x : SZ) : SZ := cond (Nat.ble x.n x.p) ⟨Nat.sub x.p x.n, 0⟩ ⟨0, Nat.sub x.n x.p⟩
/-- Absolute value, as a natural number. -/
def nabs (x : SZ) : ℕ := cond (Nat.ble x.n x.p) (Nat.sub x.p x.n) (Nat.sub x.n x.p)
def le (x y : SZ) : Bool := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
def lt (x y : SZ) : Bool := Nat.blt (Nat.add x.p y.n) (Nat.add y.p x.n)
def max (x y : SZ) : SZ := cond (le x y) y x
/-- Division of normal forms, rounding toward zero (any value is sound). -/
def div (x y : SZ) : SZ :=
  let a := x.nrm
  let b := y.nrm
  ⟨Nat.add (Nat.div a.p b.p) (Nat.div a.n b.n), Nat.add (Nat.div a.p b.n) (Nat.div a.n b.p)⟩

@[simp] theorem val_ofN (k : ℕ) : (ofN k).val = k := by simp [val, ofN]
@[simp] theorem val_neg (x : SZ) : (neg x).val = -x.val := by simp [val, neg]
@[simp] theorem val_add (x y : SZ) : (add x y).val = x.val + y.val := by
  simp [val, add]; ring
@[simp] theorem val_sub (x y : SZ) : (sub x y).val = x.val - y.val := by
  simp [val, sub]; ring
@[simp] theorem val_mul (x y : SZ) : (mul x y).val = x.val * y.val := by
  simp [val, mul]; ring
@[simp] theorem val_smul (k : ℕ) (x : SZ) : (smul k x).val = k * x.val := by
  simp [val, smul]; ring
theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hc
  have hc' : a ≤ b := Nat.le_of_not_lt hc
  have := Nat.ble_eq_true_of_le hc'
  rw [this] at h
  exact Bool.noConfusion h

theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

@[simp] theorem val_nrm (x : SZ) : (nrm x).val = x.val := by
  unfold nrm val
  cases h : Nat.ble x.n x.p
  · have := ble_false h
    simp only [Bool.cond_false, Nat.sub_eq]
    push_cast [Nat.cast_sub this.le]
    ring
  · have := ble_true h
    simp only [Bool.cond_true, Nat.sub_eq]
    push_cast [Nat.cast_sub this]
    ring
theorem nabs_eq (x : SZ) : ((nabs x : ℕ) : ℤ) = |x.val| := by
  unfold nabs val
  cases h : Nat.ble x.n x.p
  · have := ble_false h
    simp only [Bool.cond_false, Nat.sub_eq]
    rw [abs_of_neg (by omega)]
    push_cast [Nat.cast_sub this.le]
    ring
  · have := ble_true h
    simp only [Bool.cond_true, Nat.sub_eq]
    rw [abs_of_nonneg (by omega)]
    push_cast [Nat.cast_sub this]
    ring
theorem le_iff (x y : SZ) : le x y = true ↔ x.val ≤ y.val := by
  unfold le val
  rw [Nat.ble_eq]
  simp only [Nat.add_eq]
  omega
theorem lt_iff (x y : SZ) : lt x y = true ↔ x.val < y.val := by
  unfold lt val
  rw [Nat.blt_eq]
  simp only [Nat.add_eq]
  omega
@[simp] theorem val_max (x y : SZ) : (max x y).val = Max.max x.val y.val := by
  unfold max
  cases h : le x y
  · have : ¬ x.val ≤ y.val := by rw [← le_iff]; simp [h]
    simp only [Bool.cond_false]
    rw [max_eq_left (by omega)]
  · have : x.val ≤ y.val := (le_iff x y).mp h
    simp only [Bool.cond_true]
    rw [max_eq_right this]

end SZ

/-! ## Fast vectors -/

structure W12 where
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ
  w7 : ℕ
  w8 : ℕ
  w9 : ℕ
  w10 : ℕ
  w11 : ℕ

def W12.get (v : W12) : Fin 12 → ℕ
  | ⟨0, _⟩ => v.w0
  | ⟨1, _⟩ => v.w1
  | ⟨2, _⟩ => v.w2
  | ⟨3, _⟩ => v.w3
  | ⟨4, _⟩ => v.w4
  | ⟨5, _⟩ => v.w5
  | ⟨6, _⟩ => v.w6
  | ⟨7, _⟩ => v.w7
  | ⟨8, _⟩ => v.w8
  | ⟨9, _⟩ => v.w9
  | ⟨10, _⟩ => v.w10
  | ⟨_ + 11, _⟩ => v.w11

structure V12 where
  e0 : SZ
  e1 : SZ
  e2 : SZ
  e3 : SZ
  e4 : SZ
  e5 : SZ
  e6 : SZ
  e7 : SZ
  e8 : SZ
  e9 : SZ
  e10 : SZ
  e11 : SZ

def V12.get (v : V12) : Fin 12 → SZ
  | ⟨0, _⟩ => v.e0
  | ⟨1, _⟩ => v.e1
  | ⟨2, _⟩ => v.e2
  | ⟨3, _⟩ => v.e3
  | ⟨4, _⟩ => v.e4
  | ⟨5, _⟩ => v.e5
  | ⟨6, _⟩ => v.e6
  | ⟨7, _⟩ => v.e7
  | ⟨8, _⟩ => v.e8
  | ⟨9, _⟩ => v.e9
  | ⟨10, _⟩ => v.e10
  | ⟨_ + 11, _⟩ => v.e11

def V12.zero : V12 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Add `x` at position `k`. -/
def V12.addAt (v : V12) (k : ℕ) (x : SZ) : V12 :=
  ⟨cond (Nat.beq 0 k) (v.e0.add x) v.e0,
   cond (Nat.beq 1 k) (v.e1.add x) v.e1,
   cond (Nat.beq 2 k) (v.e2.add x) v.e2,
   cond (Nat.beq 3 k) (v.e3.add x) v.e3,
   cond (Nat.beq 4 k) (v.e4.add x) v.e4,
   cond (Nat.beq 5 k) (v.e5.add x) v.e5,
   cond (Nat.beq 6 k) (v.e6.add x) v.e6,
   cond (Nat.beq 7 k) (v.e7.add x) v.e7,
   cond (Nat.beq 8 k) (v.e8.add x) v.e8,
   cond (Nat.beq 9 k) (v.e9.add x) v.e9,
   cond (Nat.beq 10 k) (v.e10.add x) v.e10,
   cond (Nat.beq 11 k) (v.e11.add x) v.e11⟩

/-- `a • u + b • v`. -/
def V12.lin2 (a : SZ) (u : V12) (b : SZ) (v : V12) : V12 :=
  ⟨(a.mul u.e0).add (b.mul v.e0),
   (a.mul u.e1).add (b.mul v.e1),
   (a.mul u.e2).add (b.mul v.e2),
   (a.mul u.e3).add (b.mul v.e3),
   (a.mul u.e4).add (b.mul v.e4),
   (a.mul u.e5).add (b.mul v.e5),
   (a.mul u.e6).add (b.mul v.e6),
   (a.mul u.e7).add (b.mul v.e7),
   (a.mul u.e8).add (b.mul v.e8),
   (a.mul u.e9).add (b.mul v.e9),
   (a.mul u.e10).add (b.mul v.e10),
   (a.mul u.e11).add (b.mul v.e11)⟩

def V12.sub (u v : V12) : V12 :=
  ⟨u.e0.sub v.e0, u.e1.sub v.e1, u.e2.sub v.e2, u.e3.sub v.e3, u.e4.sub v.e4, u.e5.sub v.e5, u.e6.sub v.e6, u.e7.sub v.e7, u.e8.sub v.e8, u.e9.sub v.e9, u.e10.sub v.e10, u.e11.sub v.e11⟩

/-- `acc + k • v`. -/
def V12.smulAdd (acc : V12) (k : ℕ) (v : V12) : V12 :=
  ⟨acc.e0.add (v.e0.smul k),
   acc.e1.add (v.e1.smul k),
   acc.e2.add (v.e2.smul k),
   acc.e3.add (v.e3.smul k),
   acc.e4.add (v.e4.smul k),
   acc.e5.add (v.e5.smul k),
   acc.e6.add (v.e6.smul k),
   acc.e7.add (v.e7.smul k),
   acc.e8.add (v.e8.smul k),
   acc.e9.add (v.e9.smul k),
   acc.e10.add (v.e10.smul k),
   acc.e11.add (v.e11.smul k)⟩

/-- `Σ |v i| * w i`. -/
def V12.absW (v : V12) (w : W12) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul v.e0.nabs w.w0) (Nat.mul v.e1.nabs w.w1)) (Nat.mul v.e2.nabs w.w2)) (Nat.mul v.e3.nabs w.w3)) (Nat.mul v.e4.nabs w.w4)) (Nat.mul v.e5.nabs w.w5)) (Nat.mul v.e6.nabs w.w6)) (Nat.mul v.e7.nabs w.w7)) (Nat.mul v.e8.nabs w.w8)) (Nat.mul v.e9.nabs w.w9)) (Nat.mul v.e10.nabs w.w10)) (Nat.mul v.e11.nabs w.w11)

theorem cond_beq_val (j k : ℕ) (e x : SZ) :
    (cond (Nat.beq j k) (e.add x) e).val = e.val + (if j = k then x.val else 0) := by
  by_cases h : j = k
  · subst h
    simp
  · have h' : Nat.beq j k = false := by
      cases hb : Nat.beq j k
      · rfl
      · rw [Nat.beq_eq] at hb; exact absurd hb h
    simp [h', h]

theorem V12.get_addAt (v : V12) (k : ℕ) (x : SZ) (i : Fin 12) :
    ((v.addAt k x).get i).val = (v.get i).val + (if i.val = k then x.val else 0) := by
  fin_cases i <;> simp only [V12.addAt, V12.get] <;> exact cond_beq_val _ _ _ _

theorem V12.get_lin2 (a : SZ) (u : V12) (b : SZ) (v : V12) (i : Fin 12) :
    ((V12.lin2 a u b v).get i).val = a.val * (u.get i).val + b.val * (v.get i).val := by
  fin_cases i <;> simp [V12.lin2, V12.get]

theorem V12.get_sub (u v : V12) (i : Fin 12) :
    ((u.sub v).get i).val = (u.get i).val - (v.get i).val := by
  fin_cases i <;> simp [V12.sub, V12.get]

theorem V12.get_smulAdd (acc : V12) (k : ℕ) (v : V12) (i : Fin 12) :
    ((acc.smulAdd k v).get i).val = (acc.get i).val + k * (v.get i).val := by
  fin_cases i <;> simp [V12.smulAdd, V12.get]

theorem V12.get_zero (i : Fin 12) : (V12.zero.get i).val = 0 := by
  fin_cases i <;> simp [V12.zero, V12.get, SZ.val]

theorem V12.absW_eq (v : V12) (w : W12) :
    ((v.absW w : ℕ) : ℤ) = sum12 (fun i => |(v.get i).val| * (w.get i : ℤ)) := by
  simp only [V12.absW, sum12, Nat.add_eq, Nat.mul_eq]
  push_cast
  simp only [SZ.nabs_eq]
  rfl

/-- Box center and half-width vectors. -/
def cenW (B : Box6) : W12 :=
  ⟨Nat.add B.b0.x0 B.b0.x1, Nat.add B.b0.y0 B.b0.y1, Nat.add B.b1.x0 B.b1.x1, Nat.add B.b1.y0 B.b1.y1,
   Nat.add B.b2.x0 B.b2.x1, Nat.add B.b2.y0 B.b2.y1, Nat.add B.b3.x0 B.b3.x1, Nat.add B.b3.y0 B.b3.y1,
   Nat.add B.b4.x0 B.b4.x1, Nat.add B.b4.y0 B.b4.y1, Nat.add B.b5.x0 B.b5.x1, Nat.add B.b5.y0 B.b5.y1⟩

def wdW (B : Box6) : W12 :=
  ⟨Nat.sub B.b0.x1 B.b0.x0, Nat.sub B.b0.y1 B.b0.y0, Nat.sub B.b1.x1 B.b1.x0, Nat.sub B.b1.y1 B.b1.y0,
   Nat.sub B.b2.x1 B.b2.x0, Nat.sub B.b2.y1 B.b2.y0, Nat.sub B.b3.x1 B.b3.x0, Nat.sub B.b3.y1 B.b3.y0,
   Nat.sub B.b4.x1 B.b4.x0, Nat.sub B.b4.y1 B.b4.y0, Nat.sub B.b5.x1 B.b5.x0, Nat.sub B.b5.y1 B.b5.y0⟩

theorem cenW_get (B : Box6) (i : Fin 12) : (cenW B).get i = cenN B i := by
  fin_cases i <;> rfl

theorem wdW_get (B : Box6) (i : Fin 12) : (wdW B).get i = wdN B i := by
  fin_cases i <;> rfl

/-! ## Fast witness computation (untrusted values) -/

structure WitF where
  v0 : SZ
  v1 : SZ
  a0 : V12
  a1 : V12

/-- Coordinate `2 m + c` of a natural-number vector, as a signed value. -/
def cS (cen : W12) (m : Fin 6) (c : Fin 2) : SZ := SZ.ofN (cen.get (idx m c))

def witF (cen : W12) (ct : Contact) : WitF :=
  match ct.kind with
  | 0 =>
    ⟨SZ.ofN (Nat.mul (Nat.mul SA UU) (ct.side % 2)), SZ.ofN (Nat.mul (Nat.mul SA UU) (ct.side / 2)),
     V12.zero, V12.zero⟩
  | 1 =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let Y := SZ.ofN (Nat.mul UU ct.side)
    let num := (((xb.mul xb).add ((Y.sub yb).mul (Y.sub yb))).sub
                ((xa.mul xa).add ((Y.sub ya).mul (Y.sub ya)))).nrm
    let dx := (xb.sub xa).nrm
    let den := dx.smul 2
    let q := (den.mul dx).nrm
    ⟨(num.smul SA).div den, Y.smul SA,
     (((V12.zero.addAt (2 * ct.fa.val) (((num.sub (xa.mul den)).smul SA).div q)).addAt
        (2 * ct.fa.val + 1) ((((Y.sub ya).mul den).smul SA).div q)).addAt
        (2 * ct.fb.val) ((((xb.mul den).sub num).smul SA).div q)).addAt
        (2 * ct.fb.val + 1) ((((yb.sub Y).mul den).smul SA).div q),
     V12.zero⟩
  | 2 =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let X := SZ.ofN (Nat.mul UU ct.side)
    let num := (((yb.mul yb).add ((X.sub xb).mul (X.sub xb))).sub
                ((ya.mul ya).add ((X.sub xa).mul (X.sub xa)))).nrm
    let dy := (yb.sub ya).nrm
    let den := dy.smul 2
    let q := (den.mul dy).nrm
    ⟨X.smul SA, (num.smul SA).div den, V12.zero,
     (((V12.zero.addAt (2 * ct.fa.val) ((((X.sub xa).mul den).smul SA).div q)).addAt
        (2 * ct.fa.val + 1) (((num.sub (ya.mul den)).smul SA).div q)).addAt
        (2 * ct.fb.val) ((((xb.sub X).mul den).smul SA).div q)).addAt
        (2 * ct.fb.val + 1) ((((yb.mul den).sub num).smul SA).div q)⟩
  | _ =>
    let xa := cS cen ct.fa 0; let ya := cS cen ct.fa 1; let xb := cS cen ct.fb 0; let yb := cS cen ct.fb 1
    let xc := cS cen ct.fc 0; let yc := cS cen ct.fc 1
    let m11 := (xb.sub xa).nrm; let m12 := (yb.sub ya).nrm
    let m21 := (xc.sub xa).nrm; let m22 := (yc.sub ya).nrm
    let D := ((m11.mul m22).sub (m12.mul m21)).nrm
    let R1 := (((xb.mul xb).add (yb.mul yb)).sub ((xa.mul xa).add (ya.mul ya))).nrm
    let R2 := (((xc.mul xc).add (yc.mul yc)).sub ((xa.mul xa).add (ya.mul ya))).nrm
    let Px := ((R1.mul m22).sub (R2.mul m12)).nrm
    let Py := ((m11.mul R2).sub (m21.mul R1)).nrm
    let D2 := D.smul 2
    let E := (D2.mul D).nrm
    let ax := ((xa.mul D2).sub Px).nrm; let ay := ((ya.mul D2).sub Py).nrm
    let bx := ((xb.mul D2).sub Px).nrm; let bY := ((yb.mul D2).sub Py).nrm
    let cx := ((xc.mul D2).sub Px).nrm; let cy := ((yc.mul D2).sub Py).nrm
    let ua := (m22.sub m12).nrm; let va := (m11.sub m21).nrm
    ⟨(Px.smul SA).div D2, (Py.smul SA).div D2,
     (((((V12.zero.addAt (2 * ct.fa.val) (((ua.mul ax).smul SA).neg.div E)).addAt
        (2 * ct.fa.val + 1) (((ua.mul ay).smul SA).neg.div E)).addAt
        (2 * ct.fb.val) (((m22.mul bx).smul SA).div E)).addAt
        (2 * ct.fb.val + 1) (((m22.mul bY).smul SA).div E)).addAt
        (2 * ct.fc.val) (((m12.mul cx).smul SA).neg.div E)).addAt
        (2 * ct.fc.val + 1) (((m12.mul cy).smul SA).neg.div E),
     (((((V12.zero.addAt (2 * ct.fa.val) (((va.mul ax).smul SA).neg.div E)).addAt
        (2 * ct.fa.val + 1) (((va.mul ay).smul SA).neg.div E)).addAt
        (2 * ct.fb.val) (((m21.mul bx).smul SA).neg.div E)).addAt
        (2 * ct.fb.val + 1) (((m21.mul bY).smul SA).neg.div E)).addAt
        (2 * ct.fc.val) (((m11.mul cx).smul SA).div E)).addAt
        (2 * ct.fc.val + 1) (((m11.mul cy).smul SA).div E)⟩

/-- The integer witness read off from the fast witness. -/
def WitF.V (w : WitF) (c : Fin 2) : ℤ := if c = 0 then w.v0.val else w.v1.val
def WitF.A (w : WitF) (c : Fin 2) (i : Fin 12) : ℤ := if c = 0 then (w.a0.get i).val else (w.a1.get i).val
def WitF.row (w : WitF) (c : Fin 2) : V12 := if c = 0 then w.a0 else w.a1
def WitF.vs (w : WitF) (c : Fin 2) : SZ := if c = 0 then w.v0 else w.v1

/-- The witness function used by the fast checker, as an input to the spec. -/
def Wfast (B : Box6) (ct : Contact) : (Fin 2 → ℤ) × (Fin 2 → Fin 12 → ℤ) :=
  ((witF (cenW B) ct).V, (witF (cenW B) ct).A)

/-! ## Fast per-contact evaluation -/

def alF (w : WitF) (cen : W12) (m : Fin 6) (c : Fin 2) : SZ :=
  (w.vs c).sub (SZ.ofN (Nat.mul SA (cen.get (idx m c))))

def CF (w : WitF) (cen : W12) (m : Fin 6) : ℕ :=
  Nat.add (Nat.mul (alF w cen m 0).nabs (alF w cen m 0).nabs) (Nat.mul (alF w cen m 1).nabs (alF w cen m 1).nabs)

def gF (w : WitF) (cen : W12) (m : Fin 6) : V12 :=
  ((V12.lin2 ((alF w cen m 0).smul 2) w.a0 ((alF w cen m 1).smul 2) w.a1).addAt (2 * m.val)
      ((alF w cen m 0).smul (Nat.mul 2 SA)).neg).addAt (2 * m.val + 1)
      ((alF w cen m 1).smul (Nat.mul 2 SA)).neg

def gapF (w : WitF) (cen wd : W12) (m : Fin 6) (c : Fin 2) : ℕ :=
  Nat.sub (alF w cen m c).nabs (Nat.add ((w.row c).absW wd) (Nat.mul SA (wd.get (idx m c))))

def farF (w : WitF) (cen wd : W12) (o m : Fin 6) : Bool :=
  Nat.ble (Nat.add (CF w cen o) ((gF w cen o).absW wd))
    (Nat.add (Nat.mul (gapF w cen wd m 0) (gapF w cen wd m 0)) (Nat.mul (gapF w cen wd m 1) (gapF w cen wd m 1)))

def shortF (w : WitF) (cen wd : W12) (o m : Fin 6) : SZ :=
  ((SZ.ofN (CF w cen o)).sub (SZ.ofN (CF w cen m))).add (SZ.ofN (((gF w cen o).sub (gF w cen m)).absW wd))

def facDF (w : WitF) (cen wd : W12) (o m : Fin 6) : SZ :=
  cond (Nat.beq m.val o.val) ⟨0, 0⟩ (cond (farF w cen wd o m) ⟨0, 0⟩ (shortF w cen wd o m))

def DeltaF (w : WitF) (cen wd : W12) (o : Fin 6) : SZ :=
  SZ.max (SZ.max (SZ.max (facDF w cen wd o 0) (facDF w cen wd o 1))
      (SZ.max (facDF w cen wd o 2) (facDF w cen wd o 3)))
    (SZ.max (facDF w cen wd o 4) (facDF w cen wd o 5))

def inQF (w : WitF) (wd : W12) : Bool :=
  SZ.le (SZ.ofN (w.a0.absW wd)) w.v0 && SZ.le (w.v0.add (SZ.ofN (w.a0.absW wd))) (SZ.ofN (Nat.mul SA UU)) &&
  SZ.le (SZ.ofN (w.a1.absW wd)) w.v1 && SZ.le (w.v1.add (SZ.ofN (w.a1.absW wd))) (SZ.ofN (Nat.mul SA UU))

/-! ## Fast leaf evaluation -/

structure Acc where
  ok : Bool
  tot : SZ
  g : V12
  mu : ℕ

def stepF (cen wd : W12) (acc : Acc) (ct : Contact) : Acc :=
  let w := witF cen ct
  ⟨acc.ok && inQF w wd,
   acc.tot.add (((SZ.ofN (CF w cen ct.own)).sub (DeltaF w cen wd ct.own)).smul ct.mu),
   acc.g.smulAdd ct.mu (gF w cen ct.own),
   Nat.add acc.mu ct.mu⟩

def leafF (Tn Td : ℕ) (B : Box6) (cs : List Contact) : Bool :=
  let cen := cenW B
  let wd := wdW B
  let acc := cs.foldl (stepF cen wd) ⟨true, ⟨0, 0⟩, V12.zero, 0⟩
  acc.ok && SZ.lt (SZ.ofN (Nat.mul (Nat.mul acc.mu (Nat.mul (Nat.mul SA UU) (Nat.mul SA UU))) Tn))
    ((acc.tot.sub (SZ.ofN (acc.g.absW wd))).smul Td)

/-! ## The fast checker computes the spec quantities -/

section Bridge

variable (B : Box6) (ct : Contact)

theorem natsub_cast (a b : ℕ) : ((Nat.sub a b : ℕ) : ℤ) = max 0 ((a : ℤ) - b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le h]; simp; omega
  · rw [Nat.sub_eq, Nat.cast_sub h]; rw [max_eq_right (by omega)]

theorem WitF.V_eq (w : WitF) (c : Fin 2) : w.V c = (w.vs c).val := by
  fin_cases c <;> simp [WitF.V, WitF.vs]

theorem WitF.A_eq (w : WitF) (c : Fin 2) (i : Fin 12) : w.A c i = ((w.row c).get i).val := by
  fin_cases c <;> simp [WitF.A, WitF.row]

theorem alpha_eq (w : WitF) (m : Fin 6) (c : Fin 2) :
    alphaZ w.V B m c = (alF w (cenW B) m c).val := by
  simp [alphaZ, alF, WitF.V_eq, cenW_get]

theorem CZ_eq (w : WitF) (m : Fin 6) : CZ w.V B m = (CF w (cenW B) m : ℤ) := by
  unfold CZ CF
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [SZ.nabs_eq, SZ.nabs_eq, alpha_eq, alpha_eq]
  simp only [abs_mul_abs_self]
  ring

theorem idx_iff (i : Fin 12) (m : Fin 6) (c : Fin 2) : i = idx m c ↔ i.val = 2 * m.val + c.val := by
  constructor
  · intro h; subst h; rfl
  · intro h; exact Fin.ext h

theorem gZ_eq (w : WitF) (m : Fin 6) (i : Fin 12) :
    gZ w.V w.A B m i = ((gF w (cenW B) m).get i).val := by
  unfold gZ gF LamZ
  rw [V12.get_addAt, V12.get_addAt, V12.get_lin2]
  rw [alpha_eq, alpha_eq, WitF.A_eq, WitF.A_eq]
  simp only [WitF.row, Fin.isValue, ite_true, one_ne_zero, ite_false, SZ.val_smul, SZ.val_neg,
    Nat.mul_eq, idx_iff, Fin.val_zero, Fin.val_one, add_zero]
  split_ifs <;> push_cast <;> ring

theorem absW_eq_fast (v : V12) (f : Fin 12 → ℤ) (hf : ∀ i, f i = (v.get i).val) :
    absW f B = (v.absW (wdW B) : ℤ) := by
  rw [V12.absW_eq]
  unfold absW
  congr 1
  funext i
  rw [hf, wdW_get]

theorem gapZ_eq (w : WitF) (m : Fin 6) (c : Fin 2) :
    gapZ w.V w.A B m c = (gapF w (cenW B) (wdW B) m c : ℤ) := by
  unfold gapZ gapF
  rw [natsub_cast, SZ.nabs_eq, ← alpha_eq]
  rw [absW_eq_fast B (w.row c) (w.A c) (fun i => WitF.A_eq w c i)]
  simp [Nat.add_eq, Nat.mul_eq, wdW_get]

theorem absg_eq (w : WitF) (m : Fin 6) :
    absW (gZ w.V w.A B m) B = ((gF w (cenW B) m).absW (wdW B) : ℤ) :=
  absW_eq_fast B _ _ (fun i => gZ_eq B w m i)

theorem decide_le_cast (a b c d : ℕ) :
    decide ((a : ℤ) + b ≤ (c : ℤ) ^ 2 + (d : ℤ) ^ 2) =
      Nat.ble (Nat.add a b) (Nat.add (Nat.mul c c) (Nat.mul d d)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, Nat.add_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
  constructor
  · intro h
    have : ((a + b : ℕ) : ℤ) ≤ ((c * c + d * d : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  · intro h
    have := (Nat.cast_le (α := ℤ)).mpr h
    push_cast at this
    nlinarith

theorem farOK_eq (w : WitF) (o m : Fin 6) :
    farOK w.V w.A B o m = farF w (cenW B) (wdW B) o m := by
  unfold farOK farF
  rw [CZ_eq, absg_eq, gapZ_eq, gapZ_eq]
  exact decide_le_cast _ _ _ _

theorem shortZ_eq (w : WitF) (o m : Fin 6) :
    shortZ w.V w.A B o m = (shortF w (cenW B) (wdW B) o m).val := by
  unfold shortZ shortF
  rw [CZ_eq, CZ_eq]
  rw [absW_eq_fast B ((gF w (cenW B) o).sub (gF w (cenW B) m)) (fun i => gZ w.V w.A B o i - gZ w.V w.A B m i)
    (fun i => by rw [V12.get_sub, gZ_eq, gZ_eq])]
  simp

theorem facD_eq (w : WitF) (o m : Fin 6) :
    facD w.V w.A B o m = (facDF w (cenW B) (wdW B) o m).val := by
  unfold facD facDF
  by_cases h : m = o
  · subst h
    simp [SZ.val]
  · have : Nat.beq m.val o.val = false := by
      cases hb : Nat.beq m.val o.val
      · rfl
      · rw [Nat.beq_eq] at hb; exact absurd (Fin.ext hb) h
    simp only [h, ite_false, this, Bool.cond_false]
    rw [farOK_eq]
    cases farF w (cenW B) (wdW B) o m
    · simp [shortZ_eq]
    · simp [SZ.val]

theorem DeltaZ_eq (w : WitF) (o : Fin 6) :
    DeltaZ w.V w.A B o = (DeltaF w (cenW B) (wdW B) o).val := by
  unfold DeltaZ DeltaF
  simp only [SZ.val_max, facD_eq]

theorem SZ.le_eq_decide (x y : SZ) : SZ.le x y = decide (x.val ≤ y.val) := by
  cases h : SZ.le x y
  · have : ¬ x.val ≤ y.val := by rw [← SZ.le_iff]; simp [h]
    simp [this]
  · have : x.val ≤ y.val := (SZ.le_iff x y).mp h
    simp [this]

theorem inQ_eq (w : WitF) : inQ w.V w.A B = inQF w (wdW B) := by
  unfold inQ inQF
  rw [absW_eq_fast B w.a0 (w.A 0) (fun i => by simp [WitF.A]),
      absW_eq_fast B w.a1 (w.A 1) (fun i => by simp [WitF.A])]
  have e0 : w.V 0 = w.v0.val := by simp [WitF.V]
  have e1 : w.V 1 = w.v1.val := by simp [WitF.V]
  rw [e0, e1]
  simp only [SZ.le_eq_decide, SZ.val_ofN, SZ.val_add, Nat.mul_eq, sub_nonneg, Nat.cast_mul]

end Bridge

/-! ## The fast leaf check implies the spec leaf check -/

theorem foldl_inv (cen wd : W12) (cs : List Contact) (acc0 : Acc) :
    (cs.foldl (stepF cen wd) acc0).ok = (acc0.ok && cs.all (fun ct => inQF (witF cen ct) wd)) ∧
    (cs.foldl (stepF cen wd) acc0).tot.val = acc0.tot.val +
      (cs.map (fun ct => (ct.mu : ℤ) * ((CF (witF cen ct) cen ct.own : ℤ) -
        (DeltaF (witF cen ct) cen wd ct.own).val))).sum ∧
    (∀ i, ((cs.foldl (stepF cen wd) acc0).g.get i).val = (acc0.g.get i).val +
      (cs.map (fun ct => (ct.mu : ℤ) * ((gF (witF cen ct) cen ct.own).get i).val)).sum) ∧
    (cs.foldl (stepF cen wd) acc0).mu = acc0.mu + (cs.map Contact.mu).sum := by
  induction cs generalizing acc0 with
  | nil => simp
  | cons ct t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (stepF cen wd acc0 ct)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1]; simp [stepF, Bool.and_assoc]
    · rw [h2]; simp [stepF]; ring
    · intro i; rw [h3 i]; simp [stepF, V12.get_smulAdd]; ring
    · rw [h4]; simp [stepF, Nat.add_eq]; ring

theorem leafF_imp (Tn Td : ℕ) (B : Box6) (cs : List Contact) (h : leafF Tn Td B cs = true) :
    leafOK Wfast Tn Td B cs = true := by
  unfold leafF at h
  obtain ⟨i1, i2, i3, i4⟩ := foldl_inv (cenW B) (wdW B) cs ⟨true, ⟨0, 0⟩, V12.zero, 0⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  rw [i1] at hok
  simp only [Bool.true_and, List.all_eq_true] at hok
  rw [SZ.lt_iff] at hlt
  simp only [SZ.val_ofN, SZ.val_smul, SZ.val_sub, Nat.mul_eq] at hlt
  -- the spec quantities
  have eVal : (cs.map (ctVal Wfast B)).sum =
      (cs.map (fun ct => (ct.mu : ℤ) * ((CF (witF (cenW B) ct) (cenW B) ct.own : ℤ) -
        (DeltaF (witF (cenW B) ct) (cenW B) (wdW B) ct.own).val))).sum := by
    congr 1
    apply List.map_congr_left
    intro ct _
    simp only [ctVal, Wfast]
    rw [CZ_eq, DeltaZ_eq]
  have eG : ∀ i, leafG Wfast B cs i =
      (cs.map (fun ct => (ct.mu : ℤ) * ((gF (witF (cenW B) ct) (cenW B) ct.own).get i).val)).sum := by
    intro i
    unfold leafG
    congr 1
    apply List.map_congr_left
    intro ct _
    simp only [ctG, Wfast]
    rw [gZ_eq]
  set acc := cs.foldl (stepF (cenW B) (wdW B)) ⟨true, ⟨0, 0⟩, V12.zero, 0⟩ with hacc
  have eAbs : absW (leafG Wfast B cs) B = (acc.g.absW (wdW B) : ℤ) := by
    apply absW_eq_fast
    intro i
    rw [eG, i3 i, V12.get_zero]
    ring
  have eMu : leafMu cs = acc.mu := by rw [i4]; simp [leafMu]
  have eTot : acc.tot.val = (cs.map (ctVal Wfast B)).sum := by
    rw [i2, eVal]; simp [SZ.val]
  unfold leafOK
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro ct hct
    simp only [Wfast]
    rw [inQ_eq]
    exact hok ct hct
  · unfold leafVal
    rw [eMu, eAbs, ← eTot]
    push_cast at hlt ⊢
    linarith

/-- FAST LEAF SOUNDNESS.  If the kernel-evaluated fast check passes, no
    configuration in the box covers the closed unit square with squared
    radius at most `Tn/Td`. -/
theorem leafF_sound (Tn Td : ℕ) (hTd : 0 < Td) (B : Box6) (cs : List Contact)
    (hok : leafF Tn Td B cs = true) (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (r : ℝ) (hr : r ^ 2 ≤ (Tn : ℝ) / Td)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (G m) ≤ r ^ 2) : False :=
  leafOK_sound Wfast Tn Td hTd B cs (leafF_imp Tn Td B cs hok) G hG r hr hcov

#print axioms contact_bound
#print axioms combine_list
#print axioms contact_int
#print axioms leafOK_sound
#print axioms leafF_imp
#print axioms leafF_sound

end P6G
