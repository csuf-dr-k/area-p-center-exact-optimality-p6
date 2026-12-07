import Mathlib

/-!
# P6Loc: localization engine (B5).  Part I = P6Exclusion (exclusion
# branch-and-bound); Part II = P6Lag (Lagrangian box leaves); Part III = a
# goal-predicate branch-and-bound combining both, with region leaves.

Self-contained.  `RealPoint`, `sqDist`, `inUnitSquare` are copied verbatim
from the audited V28/V29 development; the anchor labeling of V29
(`square_six_disc_cover_has_anchor_labeling`) is reproduced with its proof.

Certificates are lists of instructions executed by a stack machine over
integer-scaled boxes (coordinates are integers divided by `SC = 2^30`), so
the kernel evaluates only integer arithmetic.  The certificate generator is
untrusted; soundness is proved once for the checker.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P6X

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

/-! ## Anchor labeling (Version 29, reproduced) -/

noncomputable def anchor : Fin 6 → RealPoint :=
  ![(0, 0), (1, 0), (0, (2:ℝ)/3), (1, (2:ℝ)/3),
    ((1:ℝ)/2, (1:ℝ)/3), ((1:ℝ)/2, 1)]

theorem anchors_separated (i j : Fin 6) (hij : i ≠ j) :
    (13:ℝ)/36 ≤ sqDist (anchor i) (anchor j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [anchor, sqDist] at *

theorem anchor_in_square (i : Fin 6) : inUnitSquare (anchor i) := by
  fin_cases i <;> norm_num [anchor, inUnitSquare]

theorem same_disk_pair_bound (x y z : RealPoint) (B : ℝ)
    (hx : sqDist x z ≤ B) (hy : sqDist y z ≤ B) :
    sqDist x y ≤ 4*B := by
  dsimp [sqDist] at *
  nlinarith [sq_nonneg ((x.1-z.1) + (y.1-z.1)),
              sq_nonneg ((x.2-z.2) + (y.2-z.2))]

theorem distinct_anchors_choose_distinct_disks
    (F : Fin 6 → RealPoint) (B : ℝ)
    (hB : B < (13:ℝ)/144)
    (hcover : ∀ k : Fin 6, ∃ i : Fin 6,
      sqDist (anchor k) (F i) ≤ B) :
    ∃ sigma : Fin 6 → Fin 6,
      Function.Injective sigma ∧
      ∀ k : Fin 6, sqDist (anchor k) (F (sigma k)) ≤ B := by
  classical
  let sigma : Fin 6 → Fin 6 := fun k => Classical.choose (hcover k)
  have hsigma : ∀ k : Fin 6,
      sqDist (anchor k) (F (sigma k)) ≤ B := by
    intro k
    exact Classical.choose_spec (hcover k)
  have hinj : Function.Injective sigma := by
    intro i j heq
    by_contra hne
    have hsep := anchors_separated i j hne
    have hj : sqDist (anchor j) (F (sigma i)) ≤ B := by
      simpa [heq] using hsigma j
    have hpair := same_disk_pair_bound
      (anchor i) (anchor j) (F (sigma i)) B (hsigma i) hj
    linarith
  exact ⟨sigma, hinj, hsigma⟩

theorem three_tenths_squared_below_anchor_threshold
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ (3:ℝ)/10) :
    r^2 < (13:ℝ)/144 := by
  have hprod : 0 ≤ ((3:ℝ)/10-r)*((3:ℝ)/10+r) := by
    apply mul_nonneg
    · linarith
    · linarith
  nlinarith

theorem square_six_disc_cover_has_anchor_labeling
    (F : Fin 6 → RealPoint) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ (3:ℝ)/10)
    (hcover : ∀ x : RealPoint, inUnitSquare x →
      ∃ i : Fin 6, sqDist x (F i) ≤ r^2) :
    ∃ sigma : Fin 6 → Fin 6,
      Function.Injective sigma ∧
      ∀ k : Fin 6,
        sqDist (anchor k) (F (sigma k)) ≤ r^2 := by
  apply distinct_anchors_choose_distinct_disks F (r^2)
    (three_tenths_squared_below_anchor_threshold r hr0 hr)
  intro k
  exact hcover (anchor k) (anchor_in_square k)

/-- Relabeled form: after a permutation of the facilities, facility k
    covers anchor k. -/
theorem anchor_relabel (F : Fin 6 → RealPoint) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ (3:ℝ)/10)
    (hcover : ∀ x : RealPoint, inUnitSquare x →
      ∃ i : Fin 6, sqDist x (F i) ≤ r^2) :
    ∃ π : Equiv.Perm (Fin 6),
      (∀ k : Fin 6, sqDist (anchor k) (F (π k)) ≤ r^2) ∧
      ∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F (π i)) ≤ r^2 := by
  obtain ⟨σ, hinj, hσ⟩ := square_six_disc_cover_has_anchor_labeling F r hr0 hr hcover
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, fun k => hσ k, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact ⟨π.symm i, by simpa using hi⟩

/-! ## Natural-number-scaled boxes

Coordinates are natural numbers divided by `SC = 2^30`.  All certificate
arithmetic uses `Nat` (GMP-accelerated in the kernel); truncated subtraction
computes interval gaps directly. -/

def SC : ℕ := 1073741824

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by
  simp only [SC]
  norm_num

structure NRect where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  deriving DecidableEq

/-- Real point p lies in the scaled box b. -/
def zIn (b : NRect) (p : RealPoint) : Prop :=
  (b.x0 : ℝ) ≤ SC * p.1 ∧ SC * p.1 ≤ (b.x1 : ℝ) ∧
  (b.y0 : ℝ) ≤ SC * p.2 ∧ SC * p.2 ≤ (b.y1 : ℝ)

/-- Maximum on ℕ via the kernel-accelerated `Nat.ble`. -/
def nmax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  by_cases h : a ≤ b
  · have : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [this, max_eq_right h]
    rfl
  · have : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [this, max_eq_left (le_of_lt (not_le.mp h))]
    rfl

/-- Gap between the scaled coordinate a and the interval [b0, b1]. -/
def gapN (a b0 b1 : ℕ) : ℕ := nmax (Nat.sub a b1) (Nat.sub b0 a)

def sqN (g : ℕ) : ℕ := Nat.mul g g

def minSqN (px py : ℕ) (b : NRect) : ℕ :=
  Nat.add (sqN (gapN px b.x0 b.x1)) (sqN (gapN py b.y0 b.y1))

noncomputable def ptN (px py : ℕ) : RealPoint := ((px : ℝ) / SC, (py : ℝ) / SC)

theorem gapN_le (a b0 b1 : ℕ) (t : ℝ) (h0 : (b0 : ℝ) ≤ t) (h1 : t ≤ (b1 : ℝ)) :
    ((gapN a b0 b1 : ℕ) : ℝ) ≤ |(a : ℝ) - t| := by
  unfold gapN
  rw [nmax_eq, Nat.sub_eq, Nat.sub_eq, Nat.cast_max]
  apply max_le
  · rcases le_total b1 a with h | h
    · rw [Nat.cast_sub h]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le h]
      simp
  · rcases le_total a b0 with h | h
    · rw [Nat.cast_sub h]
      exact le_trans (show (b0 : ℝ) - a ≤ -((a : ℝ) - t) by linarith) (neg_le_abs _)
    · rw [Nat.sub_eq_zero_of_le h]
      simp

theorem gapN_sq (a b0 b1 : ℕ) (t : ℝ) (h0 : (b0 : ℝ) ≤ t) (h1 : t ≤ (b1 : ℝ)) :
    ((gapN a b0 b1 : ℕ) : ℝ) * ((gapN a b0 b1 : ℕ) : ℝ) ≤ ((a : ℝ) - t) ^ 2 := by
  have h := gapN_le a b0 b1 t h0 h1
  have hg : (0 : ℝ) ≤ ((gapN a b0 b1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((gapN a b0 b1 : ℕ) : ℝ) * ((gapN a b0 b1 : ℕ) : ℝ) ≤ |(a : ℝ) - t| * |(a : ℝ) - t| :=
        mul_le_mul h h hg (abs_nonneg _)
    _ = ((a : ℝ) - t) ^ 2 := by rw [← sq, sq_abs]

theorem minSqN_sound (px py : ℕ) (b : NRect) (f : RealPoint) (hf : zIn b f) :
    ((minSqN px py b : ℕ) : ℝ) ≤ (SC : ℝ) ^ 2 * sqDist (ptN px py) f := by
  obtain ⟨h0, h1, h2, h3⟩ := hf
  have e1 := gapN_sq px b.x0 b.x1 _ h0 h1
  have e2 := gapN_sq py b.y0 b.y1 _ h2 h3
  have hS : (SC : ℝ) ≠ 0 := ne_of_gt SC_pos
  have hid : (SC : ℝ) ^ 2 * sqDist (ptN px py) f =
      ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 := by
    unfold sqDist ptN
    field_simp
  rw [hid]
  unfold minSqN sqN
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  linarith

/-! ## Certificate instructions and the stack-machine checker

Radius threshold L = Ln / Ld.  "Point (px,py) is out of reach of box b at
radius L":  Ln^2 SC^2 < Ld^2 minSqN. -/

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

def Box6.set (B : Box6) : Fin 6 → NRect → Box6
  | ⟨0, _⟩, r => { B with b0 := r }
  | ⟨1, _⟩, r => { B with b1 := r }
  | ⟨2, _⟩, r => { B with b2 := r }
  | ⟨3, _⟩, r => { B with b3 := r }
  | ⟨4, _⟩, r => { B with b4 := r }
  | ⟨_ + 5, _⟩, r => { B with b5 := r }

theorem Box6.get_set (B : Box6) (i : Fin 6) (r : NRect) (j : Fin 6) :
    (B.set i r).get j = if j = i then r else B.get j := by
  fin_cases i <;> fin_cases j <;> rfl

inductive Ins where
  /-- witness: the point is out of reach of every facility box -/
  | W : ℕ → ℕ → Ins
  /-- facility box i is empty -/
  | E : Fin 6 → Ins
  /-- contraction of facility i using point (px,py) to the new box -/
  | C : Fin 6 → ℕ → ℕ → NRect → Ins
  /-- split facility i on axis (false = x, true = y) at m -/
  | S : Fin 6 → Bool → ℕ → Ins

def inQN (px py : ℕ) : Bool := Nat.ble px SC && Nat.ble py SC

def farN (T D : ℕ) (px py : ℕ) (b : NRect) : Bool := Nat.blt T (Nat.mul D (minSqN px py b))

def allFar (T D : ℕ) (B : Box6) (px py : ℕ) : Bool :=
  farN T D px py B.b0 && farN T D px py B.b1 && farN T D px py B.b2 &&
  farN T D px py B.b3 && farN T D px py B.b4 && farN T D px py B.b5

def othersFar (T D : ℕ) (B : Box6) (i : Fin 6) (px py : ℕ) : Bool :=
  (decide (i = 0) || farN T D px py B.b0) && (decide (i = 1) || farN T D px py B.b1) &&
  (decide (i = 2) || farN T D px py B.b2) && (decide (i = 3) || farN T D px py B.b3) &&
  (decide (i = 4) || farN T D px py B.b4) && (decide (i = 5) || farN T D px py B.b5)

/-- Validity of a contraction of box b to nb using point (px,py). -/
def conValid (T D : ℕ) (b : NRect) (px py : ℕ) (nb : NRect) : Bool :=
  let dxm := gapN px b.x0 b.x1
  let dym := gapN py b.y0 b.y1
  (Nat.ble nb.x0 b.x0 ||
    (Nat.ble nb.x0 px && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub px nb.x0)) (sqN dym))))) &&
  (Nat.ble b.x1 nb.x1 ||
    (Nat.ble px nb.x1 && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub nb.x1 px)) (sqN dym))))) &&
  (Nat.ble nb.y0 b.y0 ||
    (Nat.ble nb.y0 py && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub py nb.y0)) (sqN dxm))))) &&
  (Nat.ble b.y1 nb.y1 ||
    (Nat.ble py nb.y1 && Nat.ble T (Nat.mul D (Nat.add (sqN (Nat.sub nb.y1 py)) (sqN dxm)))))

def emptyN (b : NRect) : Bool := Nat.blt b.x1 b.x0 || Nat.blt b.y1 b.y0

def lowerPart (b : NRect) (ax : Bool) (m : ℕ) : NRect :=
  cond ax ⟨b.x0, b.x1, b.y0, m⟩ ⟨b.x0, m, b.y0, b.y1⟩

def upperPart (b : NRect) (ax : Bool) (m : ℕ) : NRect :=
  cond ax ⟨b.x0, b.x1, m, b.y1⟩ ⟨m, b.x1, b.y0, b.y1⟩

/-- Stack machine.  T = Ln^2 SC^2 and D = Ld^2 are passed precomputed. -/
def run (T D : ℕ) : List Ins → List Box6 → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | .W px py :: rest, B :: stk => inQN px py && allFar T D B px py && run T D rest stk
  | .E i :: rest, B :: stk => emptyN (B.get i) && run T D rest stk
  | .C i px py nb :: rest, B :: stk =>
      inQN px py && othersFar T D B i px py && conValid T D (B.get i) px py nb &&
        run T D rest (B.set i nb :: stk)
  | .S i ax m :: rest, B :: stk =>
      run T D rest (B.set i (lowerPart (B.get i) ax m) ::
        B.set i (upperPart (B.get i) ax m) :: stk)

/-! ## Soundness

`hT : T = Ln^2 SC^2`, `hD : D = Ld^2`; radius condition `Ld^2 r^2 ≤ Ln^2`. -/

def Infeasible (Ln Ld : ℕ) (B : Box6) : Prop :=
  ∀ F : Fin 6 → RealPoint, (∀ i, zIn (B.get i) (F i)) → ∀ r : ℝ,
    (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ r ^ 2) → False

theorem inQN_sound (px py : ℕ) (h : inQN px py = true) : inUnitSquare (ptN px py) := by
  simp only [inQN, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h4⟩ := h
  have hS := SC_pos
  have c2 : (px : ℝ) ≤ SC := by exact_mod_cast h2
  have c4 : (py : ℝ) ≤ SC := by exact_mod_cast h4
  unfold ptN inUnitSquare
  refine ⟨div_nonneg (Nat.cast_nonneg _) hS.le, ?_, div_nonneg (Nat.cast_nonneg _) hS.le, ?_⟩
  · rw [div_le_one hS]; exact c2
  · rw [div_le_one hS]; exact c4

theorem farN_sound (Ln Ld : ℕ) (px py : ℕ) (b : NRect)
    (h : farN (Ln ^ 2 * SC ^ 2) (Ld ^ 2) px py b = true)
    (f : RealPoint) (hf : zIn b f) (r : ℝ) (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) :
    r ^ 2 < sqDist (ptN px py) f := by
  simp only [farN, Nat.blt_eq, Nat.mul_eq] at h
  have h' : (Ln : ℝ) ^ 2 * (SC : ℝ) ^ 2 < (Ld : ℝ) ^ 2 * ((minSqN px py b : ℕ) : ℝ) := by
    exact_mod_cast h
  have hm := minSqN_sound px py b f hf
  have hS2 : 0 < (SC : ℝ) ^ 2 := by have := SC_pos; positivity
  have hLd : 0 ≤ (Ld : ℝ) ^ 2 := sq_nonneg _
  by_contra hc
  push Not at hc
  have e1 : (Ld : ℝ) ^ 2 * ((minSqN px py b : ℕ) : ℝ) ≤
      (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * sqDist (ptN px py) f) :=
    mul_le_mul_of_nonneg_left hm hLd
  have e2 : (SC : ℝ) ^ 2 * sqDist (ptN px py) f ≤ (SC : ℝ) ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left hc hS2.le
  have e3 : (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * sqDist (ptN px py) f) ≤
      (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * r ^ 2) :=
    mul_le_mul_of_nonneg_left e2 hLd
  have e4 : (Ld : ℝ) ^ 2 * ((SC : ℝ) ^ 2 * r ^ 2) ≤ (SC : ℝ) ^ 2 * (Ln : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hr hS2.le
    nlinarith
  nlinarith

theorem allFar_sound (Ln Ld : ℕ) (B : Box6) (px py : ℕ)
    (h : allFar (Ln ^ 2 * SC ^ 2) (Ld ^ 2) B px py = true)
    (F : Fin 6 → RealPoint) (hF : ∀ i, zIn (B.get i) (F i)) (r : ℝ)
    (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) (i : Fin 6) :
    r ^ 2 < sqDist (ptN px py) (F i) := by
  have hfar : farN (Ln ^ 2 * SC ^ 2) (Ld ^ 2) px py (B.get i) = true := by
    simp only [allFar, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  exact farN_sound Ln Ld px py (B.get i) hfar (F i) (hF i) r hr

theorem othersFar_sound (T D : ℕ) (B : Box6) (i : Fin 6) (px py : ℕ)
    (h : othersFar T D B i px py = true) (j : Fin 6) (hj : j ≠ i) :
    farN T D px py (B.get j) = true := by
  simp only [othersFar, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases j
  · exact h0.resolve_left (fun e => hj e.symm)
  · exact h1.resolve_left (fun e => hj e.symm)
  · exact h2.resolve_left (fun e => hj e.symm)
  · exact h3.resolve_left (fun e => hj e.symm)
  · exact h4.resolve_left (fun e => hj e.symm)
  · exact h5.resolve_left (fun e => hj e.symm)

/-- Core inequality behind a tightened lower bound c ≤ t. -/
theorem con_lower (Lr Dr S c p g t u r : ℝ) (hD : 0 < Dr) (hS : 0 < S)
    (hc : c ≤ p) (hval : Lr * S ^ 2 ≤ Dr * ((p - c) ^ 2 + g))
    (hu : g ≤ u) (hr : Dr * r ^ 2 ≤ Lr)
    (hcov : (p - t) ^ 2 + u ≤ S ^ 2 * r ^ 2) : c ≤ t := by
  by_contra h
  push Not at h
  have hS2 : 0 < S ^ 2 := by positivity
  have h1 : (p - c) ^ 2 < (p - t) ^ 2 := by
    have ha : 0 ≤ p - c := by linarith
    have hb : p - c < p - t := by linarith
    nlinarith
  have e3 : Dr * ((p - c) ^ 2 + g) < Dr * (S ^ 2 * r ^ 2) := by
    apply mul_lt_mul_of_pos_left _ hD
    linarith
  have e4 : Dr * (S ^ 2 * r ^ 2) ≤ S ^ 2 * Lr := by
    have := mul_le_mul_of_nonneg_left hr hS2.le
    nlinarith
  nlinarith

theorem con_upper (Lr Dr S c p g t u r : ℝ) (hD : 0 < Dr) (hS : 0 < S)
    (hc : p ≤ c) (hval : Lr * S ^ 2 ≤ Dr * ((c - p) ^ 2 + g))
    (hu : g ≤ u) (hr : Dr * r ^ 2 ≤ Lr)
    (hcov : (p - t) ^ 2 + u ≤ S ^ 2 * r ^ 2) : t ≤ c := by
  have := con_lower Lr Dr S (-c) (-p) g (-t) u r hD hS (by linarith)
    (by nlinarith [hval]) hu hr (by nlinarith [hcov])
  linarith

/-- A valid contraction keeps the facility inside the new box. -/
theorem conValid_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (b : NRect) (px py : ℕ) (nb : NRect)
    (h : conValid (Ln ^ 2 * SC ^ 2) (Ld ^ 2) b px py nb = true) (f : RealPoint) (hf : zIn b f)
    (r : ℝ) (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2)
    (hcov : sqDist (ptN px py) f ≤ r ^ 2) : zIn nb f := by
  have hS := SC_pos
  have hD : (0 : ℝ) < (Ld : ℝ) ^ 2 := by
    have : (0 : ℝ) < Ld := by exact_mod_cast hLd
    positivity
  have hsc : ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 ≤ (SC : ℝ) ^ 2 * r ^ 2 := by
    have hid : (SC : ℝ) ^ 2 * sqDist (ptN px py) f =
        ((px : ℝ) - SC * f.1) ^ 2 + ((py : ℝ) - SC * f.2) ^ 2 := by
      unfold sqDist ptN
      field_simp
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hcov (by positivity)
  obtain ⟨h0, h1, h2, h3⟩ := hf
  have gx := gapN_sq px b.x0 b.x1 _ h0 h1
  have gy := gapN_sq py b.y0 b.y1 _ h2 h3
  simp only [conValid, sqN, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq,
    Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hx0 with hx | ⟨hc, hv⟩
    · have : (nb.x0 : ℝ) ≤ b.x0 := by exact_mod_cast hx
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((px : ℝ) - nb.x0) ^ 2 +
          ((gapN py b.y0 b.y1 : ℕ) : ℝ) * ((gapN py b.y0 b.y1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_lower _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gy hr hsc
  · rcases hx1 with hx | ⟨hc, hv⟩
    · have : (b.x1 : ℝ) ≤ nb.x1 := by exact_mod_cast hx
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((nb.x1 : ℝ) - px) ^ 2 +
          ((gapN py b.y0 b.y1 : ℕ) : ℝ) * ((gapN py b.y0 b.y1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_upper _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gy hr hsc
  · rcases hy0 with hy | ⟨hc, hv⟩
    · have : (nb.y0 : ℝ) ≤ b.y0 := by exact_mod_cast hy
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((py : ℝ) - nb.y0) ^ 2 +
          ((gapN px b.x0 b.x1 : ℕ) : ℝ) * ((gapN px b.x0 b.x1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_lower _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gx hr (by linarith)
  · rcases hy1 with hy | ⟨hc, hv⟩
    · have : (b.y1 : ℝ) ≤ nb.y1 := by exact_mod_cast hy
      linarith
    · have hv' : ((Ln : ℝ) ^ 2) * (SC : ℝ) ^ 2 ≤ (Ld : ℝ) ^ 2 * (((nb.y1 : ℝ) - py) ^ 2 +
          ((gapN px b.x0 b.x1 : ℕ) : ℝ) * ((gapN px b.x0 b.x1 : ℕ) : ℝ)) := by
        have := (Nat.cast_le (α := ℝ)).mpr hv
        push_cast [Nat.cast_sub hc] at this
        nlinarith [this]
      exact con_upper _ _ _ _ _ _ _ _ r hD hS (by exact_mod_cast hc) hv' gx hr (by linarith)

theorem zIn_set (B : Box6) (i : Fin 6) (nb : NRect) (F : Fin 6 → RealPoint)
    (hF : ∀ k, zIn (B.get k) (F k)) (hi : zIn nb (F i)) :
    ∀ k, zIn ((B.set i nb).get k) (F k) := by
  intro k
  rw [Box6.get_set]
  by_cases hk : k = i
  · subst hk; simpa using hi
  · simpa [hk] using hF k

/-- SOUNDNESS OF THE STACK MACHINE. -/
theorem run_sound (Ln Ld : ℕ) (hLd : 0 < Ld) :
    ∀ (ins : List Ins) (stk : List Box6), run (Ln ^ 2 * SC ^ 2) (Ld ^ 2) ins stk = true →
      ∀ B ∈ stk, Infeasible Ln Ld B := by
  intro ins
  induction ins with
  | nil =>
      intro stk h B hB
      simp only [run, List.isEmpty_iff] at h
      subst h
      simp at hB
  | cons I rest ih =>
      intro stk h
      cases stk with
      | nil => simp [run] at h
      | cons B stk =>
        cases I with
        | W px py =>
            simp only [run, Bool.and_eq_true] at h
            obtain ⟨⟨hq, hfar⟩, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hcov
              obtain ⟨i, hi⟩ := hcov _ (inQN_sound px py hq)
              have := allFar_sound Ln Ld B' px py hfar F hF r hr i
              linarith
            · exact ih stk hrest B' hB'
        | E i =>
            simp only [run, Bool.and_eq_true] at h
            obtain ⟨he, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hcov
              obtain ⟨h0, h1, h2, h3⟩ := hF i
              simp only [emptyN, Bool.or_eq_true, Nat.blt_eq] at he
              rcases he with he | he
              · have : ((B'.get i).x1 : ℝ) < (B'.get i).x0 := by exact_mod_cast he
                linarith
              · have : ((B'.get i).y1 : ℝ) < (B'.get i).y0 := by exact_mod_cast he
                linarith
            · exact ih stk hrest B' hB'
        | C i px py nb =>
            simp only [run, Bool.and_eq_true] at h
            obtain ⟨⟨⟨hq, hoth⟩, hval⟩, hrest⟩ := h
            have hnew := ih _ hrest
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hcov
              obtain ⟨j, hj⟩ := hcov _ (inQN_sound px py hq)
              by_cases hji : j = i
              · subst hji
                have hin := conValid_sound Ln Ld hLd (B'.get j) px py nb hval (F j) (hF j) r hr hj
                exact hnew _ List.mem_cons_self F (zIn_set B' j nb F hF hin) r hr hcov
              · have hc := othersFar_sound _ _ B' i px py hoth j hji
                have := farN_sound Ln Ld px py (B'.get j) hc (F j) (hF j) r hr
                linarith
            · exact hnew B' (List.mem_cons_of_mem _ hB')
        | S i ax m =>
            simp only [run] at h
            have hnew := ih _ h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hcov
              obtain ⟨h0, h1, h2, h3⟩ := hF i
              cases ax with
              | false =>
                  rcases le_total (SC * (F i).1) (m : ℝ) with hm | hm
                  · apply hnew _ List.mem_cons_self F _ r hr hcov
                    exact zIn_set B' i _ F hF ⟨h0, hm, h2, h3⟩
                  · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hcov
                    exact zIn_set B' i _ F hF ⟨hm, h1, h2, h3⟩
              | true =>
                  rcases le_total (SC * (F i).2) (m : ℝ) with hm | hm
                  · apply hnew _ List.mem_cons_self F _ r hr hcov
                    exact zIn_set B' i _ F hF ⟨h0, h1, h2, hm⟩
                  · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hcov
                    exact zIn_set B' i _ F hF ⟨h0, h1, hm, h3⟩
            · exact hnew B' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB'))

/-! ## Root boxes from the anchor labeling and the lower-bound theorem -/

def anchorQ : Fin 6 → ℚ × ℚ :=
  ![(0, 0), (1, 0), (0, 2/3), (1, 2/3), (1/2, 1/3), (1/2, 1)]

theorem anchor_eq (k : Fin 6) :
    anchor k = (((anchorQ k).1 : ℝ), ((anchorQ k).2 : ℝ)) := by
  fin_cases k <;> simp [anchor, anchorQ]

def rootOne (Ln Ld : ℕ) (k : Fin 6) (b : NRect) : Bool :=
  let a := anchorQ k
  let L : ℚ := (Ln : ℚ) / Ld
  decide ((b.x0 : ℚ) ≤ (SC : ℚ) * max 0 (a.1 - L)) &&
  decide ((SC : ℚ) * min 1 (a.1 + L) ≤ b.x1) &&
  decide ((b.y0 : ℚ) ≤ (SC : ℚ) * max 0 (a.2 - L)) &&
  decide ((SC : ℚ) * min 1 (a.2 + L) ≤ b.y1)

def rootOK (Ln Ld : ℕ) (B : Box6) : Bool :=
  rootOne Ln Ld 0 B.b0 && rootOne Ln Ld 1 B.b1 && rootOne Ln Ld 2 B.b2 &&
  rootOne Ln Ld 3 B.b3 && rootOne Ln Ld 4 B.b4 && rootOne Ln Ld 5 B.b5

theorem rootOK_get (Ln Ld : ℕ) (B : Box6) (h : rootOK Ln Ld B = true) (k : Fin 6) :
    rootOne Ln Ld k (B.get k) = true := by
  simp only [rootOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem rootOK_sound (Ln Ld : ℕ) (B : Box6) (h : rootOK Ln Ld B = true)
    (k : Fin 6) (f : RealPoint) (hf : inUnitSquare f) (r : ℝ) (hr0 : 0 ≤ r)
    (hrL : r ≤ (Ln : ℝ) / Ld) (hd : sqDist (anchor k) f ≤ r ^ 2) : zIn (B.get k) f := by
  have h' := rootOK_get Ln Ld B h k
  simp only [rootOne, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  rw [anchor_eq k] at hd
  set ax : ℝ := ((anchorQ k).1 : ℝ)
  set ay : ℝ := ((anchorQ k).2 : ℝ)
  set b := B.get k
  have hL : ((((Ln : ℚ) / Ld : ℚ)) : ℝ) = (Ln : ℝ) / Ld := by push_cast; ring
  have hS := SC_pos
  obtain ⟨f1, f2, f3, f4⟩ := hf
  unfold sqDist at hd
  simp only at hd
  have hrL' : r ≤ ((((Ln : ℚ) / Ld : ℚ)) : ℝ) := by rw [hL]; exact hrL
  have hxx := abs_le_of_sq_le_sq' (show (f.1 - ax) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ay - f.2)]) hr0
  have hyy := abs_le_of_sq_le_sq' (show (f.2 - ay) ^ 2 ≤ r ^ 2 by nlinarith [sq_nonneg (ax - f.1)]) hr0
  have c1 : ((b.x0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ax - ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  have c2 : (SC : ℝ) * min 1 (ax + ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) ≤ ((b.x1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this ⊢
    exact this
  have c3 : ((b.y0 : ℕ) : ℝ) ≤ (SC : ℝ) * max 0 (ay - ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at this ⊢
    exact this
  have c4 : (SC : ℝ) * min 1 (ay + ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) ≤ ((b.y1 : ℕ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at this ⊢
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : max 0 (ax - ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) ≤ f.1 := max_le f1 (by linarith [hxx.1])
    nlinarith
  · have : f.1 ≤ min 1 (ax + ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) := le_min f2 (by linarith [hxx.2])
    nlinarith
  · have : max 0 (ay - ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) ≤ f.2 := max_le f3 (by linarith [hyy.1])
    nlinarith
  · have : f.2 ≤ min 1 (ay + ((((Ln : ℚ) / Ld : ℚ)) : ℝ)) := le_min f4 (by linarith [hyy.2])
    nlinarith

/-- LOWER BOUND FROM A CERTIFICATE: if the root boxes pass `rootOK` and the
    instruction list is accepted, every square-feasible six-disk covering of
    the closed unit square has radius at least Ln/Ld. -/
theorem lower_bound_of_cert (Ln Ld : ℕ) (hLd : 0 < Ld)
    (hL : 10 * Ln ≤ 3 * Ld) (B0 : Box6) (hroot : rootOK Ln Ld B0 = true)
    (ins : List Ins) (hrun : run (Ln ^ 2 * SC ^ 2) (Ld ^ 2) ins [B0] = true) :
    ∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) → ∀ r : ℝ, 0 ≤ r →
      (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) →
      (Ln : ℝ) / Ld ≤ r := by
  intro G hG r hr0 hcov
  by_contra hlt
  push Not at hlt
  have hLdR : (0 : ℝ) < Ld := by exact_mod_cast hLd
  have hrL : r ≤ (Ln : ℝ) / Ld := hlt.le
  have hr3 : r ≤ 3 / 10 := by
    have : (Ln : ℝ) / Ld ≤ 3 / 10 := by
      rw [div_le_iff₀ hLdR]
      have : (10 : ℝ) * Ln ≤ 3 * Ld := by exact_mod_cast hL
      linarith
    linarith
  have hrsq : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 := by
    have h1 : (Ld : ℝ) * r ≤ Ln := by
      have := (le_div_iff₀ hLdR).mp hrL
      linarith
    have h2 : 0 ≤ (Ld : ℝ) * r := by positivity
    nlinarith
  obtain ⟨π, hanc, hcovπ⟩ := anchor_relabel G r hr0 hr3 hcov
  have hin : ∀ k, zIn (B0.get k) (G (π k)) := fun k =>
    rootOK_sound Ln Ld B0 hroot k (G (π k)) (hG _) r hr0 hrL (hanc k)
  exact run_sound Ln Ld hLd ins [B0] hrun B0 List.mem_cons_self
    (fun k => G (π k)) hin r hrsq hcovπ

/-! ## Segmented certificates and compact encoding

`Ins2` adds `X j`: the current box equals the j-th box of a list `subs` of
boxes already proved infeasible (by separate theorems, keeping each kernel
evaluation small).  Instructions may be packed into natural numbers; the
decoder needs no correctness proof because `run2` is sound for every
instruction list. -/

inductive Ins2 where
  | I : Ins → Ins2
  | X : ℕ → Ins2

def run2 (T D : ℕ) (subs : List Box6) : List Ins2 → List Box6 → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | .I (.W px py) :: rest, B :: stk => inQN px py && allFar T D B px py && run2 T D subs rest stk
  | .I (.E i) :: rest, B :: stk => emptyN (B.get i) && run2 T D subs rest stk
  | .I (.C i px py nb) :: rest, B :: stk =>
      inQN px py && othersFar T D B i px py && conValid T D (B.get i) px py nb &&
        run2 T D subs rest (B.set i nb :: stk)
  | .I (.S i ax m) :: rest, B :: stk =>
      run2 T D subs rest (B.set i (lowerPart (B.get i) ax m) ::
        B.set i (upperPart (B.get i) ax m) :: stk)
  | .X j :: rest, B :: stk =>
      (match subs[j]? with
        | some B' => decide (B = B')
        | none => false) && run2 T D subs rest stk

theorem run2_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (subs : List Box6)
    (hsub : ∀ B ∈ subs, Infeasible Ln Ld B) :
    ∀ (ins : List Ins2) (stk : List Box6), run2 (Ln ^ 2 * SC ^ 2) (Ld ^ 2) subs ins stk = true →
      ∀ B ∈ stk, Infeasible Ln Ld B := by
  intro ins
  induction ins with
  | nil =>
      intro stk h B hB
      simp only [run2, List.isEmpty_iff] at h
      subst h
      simp at hB
  | cons I rest ih =>
      intro stk h
      cases stk with
      | nil => simp [run2] at h
      | cons B stk =>
        cases I with
        | X j =>
            simp only [run2, Bool.and_eq_true] at h
            obtain ⟨hx, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · cases hj : subs[j]? with
              | none => simp [hj] at hx
              | some B'' =>
                  simp only [hj, decide_eq_true_eq] at hx
                  subst hx
                  exact hsub _ (List.mem_of_getElem? hj)
            · exact ih stk hrest B' hB'
        | I I0 =>
          cases I0 with
          | W px py =>
              simp only [run2, Bool.and_eq_true] at h
              obtain ⟨⟨hq, hfar⟩, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hcov
                obtain ⟨i, hi⟩ := hcov _ (inQN_sound px py hq)
                have := allFar_sound Ln Ld B' px py hfar F hF r hr i
                linarith
              · exact ih stk hrest B' hB'
          | E i =>
              simp only [run2, Bool.and_eq_true] at h
              obtain ⟨he, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hcov
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                simp only [emptyN, Bool.or_eq_true, Nat.blt_eq] at he
                rcases he with he | he
                · have : ((B'.get i).x1 : ℝ) < (B'.get i).x0 := by exact_mod_cast he
                  linarith
                · have : ((B'.get i).y1 : ℝ) < (B'.get i).y0 := by exact_mod_cast he
                  linarith
              · exact ih stk hrest B' hB'
          | C i px py nb =>
              simp only [run2, Bool.and_eq_true] at h
              obtain ⟨⟨⟨hq, hoth⟩, hval⟩, hrest⟩ := h
              have hnew := ih _ hrest
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hcov
                obtain ⟨j, hj⟩ := hcov _ (inQN_sound px py hq)
                by_cases hji : j = i
                · subst hji
                  have hin := conValid_sound Ln Ld hLd (B'.get j) px py nb hval (F j) (hF j) r hr hj
                  exact hnew _ List.mem_cons_self F (zIn_set B' j nb F hF hin) r hr hcov
                · have hc := othersFar_sound _ _ B' i px py hoth j hji
                  have := farN_sound Ln Ld px py (B'.get j) hc (F j) (hF j) r hr
                  linarith
              · exact hnew B' (List.mem_cons_of_mem _ hB')
          | S i ax m =>
              simp only [run2] at h
              have hnew := ih _ h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hcov
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                cases ax with
                | false =>
                    rcases le_total (SC * (F i).1) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hcov
                      exact zIn_set B' i _ F hF ⟨h0, hm, h2, h3⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hcov
                      exact zIn_set B' i _ F hF ⟨hm, h1, h2, h3⟩
                | true =>
                    rcases le_total (SC * (F i).2) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, h2, hm⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, hm, h3⟩
              · exact hnew B' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB'))

/-- Bit field extraction (kernel-accelerated shift and mask). -/
def fld (n off : ℕ) : ℕ := Nat.land (Nat.shiftRight n off) 4294967295

def fac (k : ℕ) : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩

/-- Packed instruction: tag (3 bits), facility (3 bits) and 32-bit fields. -/
def decode (n : ℕ) : Ins2 :=
  let tag := n % 8
  let i := fac (Nat.land (Nat.shiftRight n 3) 7)
  if tag = 0 then .I (.W (fld n 6) (fld n 38))
  else if tag = 1 then .I (.E i)
  else if tag = 2 then
    .I (.C i (fld n 6) (fld n 38) ⟨fld n 70, fld n 102, fld n 134, fld n 166⟩)
  else if tag = 3 then .I (.S i false (fld n 6))
  else if tag = 4 then .I (.S i true (fld n 6))
  else .X (Nat.shiftRight n 6)

def runP (T D : ℕ) (subs : List Box6) (ins : List ℕ) (stk : List Box6) : Bool :=
  run2 T D subs (ins.map decode) stk

theorem runP_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (subs : List Box6)
    (hsub : ∀ B ∈ subs, Infeasible Ln Ld B) (ins : List ℕ) (stk : List Box6)
    (h : runP (Ln ^ 2 * SC ^ 2) (Ld ^ 2) subs ins stk = true) :
    ∀ B ∈ stk, Infeasible Ln Ld B :=
  run2_sound Ln Ld hLd subs hsub _ stk h

/-- LOWER BOUND FROM A SEGMENTED CERTIFICATE. -/
theorem lower_bound_of_seg (Ln Ld : ℕ) (hLd : 0 < Ld)
    (hL : 10 * Ln ≤ 3 * Ld) (B0 : Box6) (hroot : rootOK Ln Ld B0 = true)
    (subs : List Box6) (hsub : ∀ B ∈ subs, Infeasible Ln Ld B)
    (ins : List ℕ) (hrun : runP (Ln ^ 2 * SC ^ 2) (Ld ^ 2) subs ins [B0] = true) :
    ∀ G : Fin 6 → RealPoint, (∀ i, inUnitSquare (G i)) → ∀ r : ℝ, 0 ≤ r →
      (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (G i) ≤ r ^ 2) →
      (Ln : ℝ) / Ld ≤ r := by
  intro G hG r hr0 hcov
  by_contra hlt
  push Not at hlt
  have hLdR : (0 : ℝ) < Ld := by exact_mod_cast hLd
  have hrL : r ≤ (Ln : ℝ) / Ld := hlt.le
  have hr3 : r ≤ 3 / 10 := by
    have : (Ln : ℝ) / Ld ≤ 3 / 10 := by
      rw [div_le_iff₀ hLdR]
      have : (10 : ℝ) * Ln ≤ 3 * Ld := by exact_mod_cast hL
      linarith
    linarith
  have hrsq : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 := by
    have h1 : (Ld : ℝ) * r ≤ Ln := by
      have := (le_div_iff₀ hLdR).mp hrL
      linarith
    have h2 : 0 ≤ (Ld : ℝ) * r := by positivity
    nlinarith
  obtain ⟨π, hanc, hcovπ⟩ := anchor_relabel G r hr0 hr3 hcov
  have hin : ∀ k, zIn (B0.get k) (G (π k)) := fun k =>
    rootOK_sound Ln Ld B0 hroot k (G (π k)) (hG _) r hr0 hrL (hanc k)
  exact runP_sound Ln Ld hLd subs hsub ins [B0] hrun B0 List.mem_cons_self
    (fun k => G (π k)) hin r hrsq hcovπ

/-- A segment theorem gives infeasibility of its root box. -/
theorem infeasible_of_seg (Ln Ld : ℕ) (hLd : 0 < Ld) (B : Box6) (ins : List ℕ)
    (h : runP (Ln ^ 2 * SC ^ 2) (Ld ^ 2) [] ins [B] = true) : Infeasible Ln Ld B :=
  runP_sound Ln Ld hLd [] (by simp) ins [B] h B List.mem_cons_self


/-! # Part II (merged from P6Lag.lean): Lagrangian box leaves

The basic types (`RealPoint`, `sqDist`, `inUnitSquare`, `SC`, `NRect`, `zIn`,
`Box6`, `Box6.get`) are shared with Part I.  `P6Lag.fac` is renamed `facI`. -/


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

/-- Facility and component of a coordinate index. -/
def facI (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩
def idx (m : Fin 6) (c : Fin 2) : Fin 12 := ⟨2 * m.val + c.val, by omega⟩

def crd (G : Fin 6 → RealPoint) (i : Fin 12) : ℝ :=
  if i.val % 2 = 0 then (G (facI i)).1 else (G (facI i)).2

def nlo (B : Box6) (i : Fin 12) : ℕ :=
  if i.val % 2 = 0 then (B.get (facI i)).x0 else (B.get (facI i)).y0

def nhi (B : Box6) (i : Fin 12) : ℕ :=
  if i.val % 2 = 0 then (B.get (facI i)).x1 else (B.get (facI i)).y1

/-- Box center and half-width, in units of `1/UU` with `UU = 2 SC`. -/
def UU : ℕ := 2 * SC
def cenN (B : Box6) (i : Fin 12) : ℕ := nlo B i + nhi B i
def wdN (B : Box6) (i : Fin 12) : ℕ := nhi B i - nlo B i

/-- Scale of witness motion coefficients. -/
def SA : ℕ := 1048576

theorem fac_idx (m : Fin 6) (c : Fin 2) : facI (idx m c) = m := by
  apply Fin.ext; simp [facI, idx]; omega

theorem crd_idx (G : Fin 6 → RealPoint) (m : Fin 6) (c : Fin 2) :
    crd G (idx m c) = if c = 0 then (G m).1 else (G m).2 := by
  unfold crd
  rw [fac_idx]
  fin_cases c <;> simp [idx]

theorem disp_bound (B : Box6) (G : Fin 6 → RealPoint) (hG : ∀ m, zIn (B.get m) (G m))
    (i : Fin 12) : |(UU : ℝ) * crd G i - cenN B i| ≤ wdN B i := by
  have h := hG (facI i)
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold crd cenN wdN nlo nhi
  split_ifs with hc
  · have hle : (B.get (facI i)).x0 ≤ (B.get (facI i)).x1 := by exact_mod_cast le_trans h1 h2
    rw [Nat.cast_sub hle]
    push_cast
    rw [abs_le]
    unfold UU; push_cast
    constructor <;> nlinarith
  · have hle : (B.get (facI i)).y0 ≤ (B.get (facI i)).y1 := by exact_mod_cast le_trans h3 h4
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



/-! # Part III: goal-predicate branch-and-bound for localization

`Good Ln Ld Goal B`: every configuration in the box `B` that covers the closed
unit square with radius `r` satisfying `Ld² r² ≤ Ln²` satisfies `Goal`.
Exclusion leaves (witness, empty box, Lagrangian leaf) establish `Good`
vacuously; contraction and splitting preserve it; and a box contained in a
*region* whose goodness is already known (an acceptance region, a deferred
neighbourhood, or a previously checked segment) is good. -/

def Good (Ln Ld : ℕ) (Goal : (Fin 6 → RealPoint) → Prop) (B : Box6) : Prop :=
  ∀ F : Fin 6 → RealPoint, (∀ i, zIn (B.get i) (F i)) → ∀ r : ℝ,
    (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 →
    (∀ k : Fin 6, sqDist (anchor k) (F k) ≤ r ^ 2) →
    (∀ x : RealPoint, inUnitSquare x → ∃ i : Fin 6, sqDist x (F i) ≤ r ^ 2) → Goal F

theorem good_of_infeasible (Ln Ld : ℕ) (Goal : (Fin 6 → RealPoint) → Prop) (B : Box6)
    (h : Infeasible Ln Ld B) : Good Ln Ld Goal B :=
  fun F hF r hr _ hcov => (h F hF r hr hcov).elim

def rectSub (a b : NRect) : Bool :=
  Nat.ble b.x0 a.x0 && Nat.ble a.x1 b.x1 && Nat.ble b.y0 a.y0 && Nat.ble a.y1 b.y1

def boxSub (A B : Box6) : Bool :=
  rectSub A.b0 B.b0 && rectSub A.b1 B.b1 && rectSub A.b2 B.b2 &&
  rectSub A.b3 B.b3 && rectSub A.b4 B.b4 && rectSub A.b5 B.b5

theorem rectSub_zIn (a b : NRect) (h : rectSub a b = true) (p : RealPoint) (hp : zIn a p) :
    zIn b p := by
  simp only [rectSub, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast h1) p1
  · exact le_trans p2 (by exact_mod_cast h2)
  · exact le_trans (by exact_mod_cast h3) p3
  · exact le_trans p4 (by exact_mod_cast h4)

theorem boxSub_get (A B : Box6) (h : boxSub A B = true) (i : Fin 6) :
    rectSub (A.get i) (B.get i) = true := by
  simp only [boxSub, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases i <;> assumption

theorem good_mono (Ln Ld : ℕ) (Goal : (Fin 6 → RealPoint) → Prop) (A B : Box6)
    (h : boxSub A B = true) (hB : Good Ln Ld Goal B) : Good Ln Ld Goal A :=
  fun F hF r hr hanc hcov => hB F (fun i => rectSub_zIn _ _ (boxSub_get A B h i) (F i) (hF i)) r hr hanc hcov

/-- Anchors scaled by 6: `anchor k = (anc6 k) / 6`. -/
def anc6 : Fin 6 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (6, 0)
  | ⟨2, _⟩ => (0, 4)
  | ⟨3, _⟩ => (6, 4)
  | ⟨4, _⟩ => (3, 2)
  | ⟨_ + 5, _⟩ => (3, 6)

theorem anchor_anc6 (k : Fin 6) :
    anchor k = ((((anc6 k).1 : ℕ) : ℝ) / 6, (((anc6 k).2 : ℕ) : ℝ) / 6) := by
  fin_cases k <;> simp [anchor, anc6] <;> norm_num

/-- Facility box `b` lies farther than the threshold from anchor `k`. -/
def ancFar (T D : ℕ) (k : Fin 6) (b : NRect) : Bool :=
  Nat.blt (Nat.mul 36 T)
    (Nat.mul D (Nat.add (sqN (gapN (Nat.mul (anc6 k).1 SC) (Nat.mul 6 b.x0) (Nat.mul 6 b.x1)))
                        (sqN (gapN (Nat.mul (anc6 k).2 SC) (Nat.mul 6 b.y0) (Nat.mul 6 b.y1)))))

theorem ancFar_sound (Ln Ld : ℕ) (k : Fin 6) (b : NRect)
    (h : ancFar (Ln ^ 2 * SC ^ 2) (Ld ^ 2) k b = true) (f : RealPoint) (hf : zIn b f) (r : ℝ)
    (hr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2) (hd : sqDist (anchor k) f ≤ r ^ 2) : False := by
  obtain ⟨h0, h1, h2, h3⟩ := hf
  simp only [ancFar, Nat.blt_eq, Nat.mul_eq, Nat.add_eq, sqN] at h
  have hx := gapN_sq ((anc6 k).1 * SC) (6 * b.x0) (6 * b.x1) (6 * (SC * f.1))
    (by push_cast; linarith) (by push_cast; linarith)
  have hy := gapN_sq ((anc6 k).2 * SC) (6 * b.y0) (6 * b.y1) (6 * (SC * f.2))
    (by push_cast; linarith) (by push_cast; linarith)
  have h' : (36 : ℝ) * ((Ln : ℝ) ^ 2 * (SC : ℝ) ^ 2) <
      (Ld : ℝ) ^ 2 * (((gapN ((anc6 k).1 * SC) (6 * b.x0) (6 * b.x1) : ℕ) : ℝ) *
          ((gapN ((anc6 k).1 * SC) (6 * b.x0) (6 * b.x1) : ℕ) : ℝ) +
        ((gapN ((anc6 k).2 * SC) (6 * b.y0) (6 * b.y1) : ℕ) : ℝ) *
          ((gapN ((anc6 k).2 * SC) (6 * b.y0) (6 * b.y1) : ℕ) : ℝ)) := by
    exact_mod_cast h
  rw [anchor_anc6] at hd
  unfold sqDist at hd
  simp only at hd
  have hsum : (((anc6 k).1 * SC : ℕ) - 6 * (SC * f.1)) ^ 2 + (((anc6 k).2 * SC : ℕ) - 6 * (SC * f.2)) ^ 2 =
      36 * (SC : ℝ) ^ 2 * ((((anc6 k).1 : ℕ) : ℝ) / 6 - f.1) ^ 2 + 36 * (SC : ℝ) ^ 2 *
        ((((anc6 k).2 : ℕ) : ℝ) / 6 - f.2) ^ 2 := by
    push_cast; ring
  have hS : (0 : ℝ) ≤ (SC : ℝ) ^ 2 := sq_nonneg _
  have hL : (0 : ℝ) ≤ (Ld : ℝ) ^ 2 := sq_nonneg _
  have e1 : (Ld : ℝ) ^ 2 * (36 * (SC : ℝ) ^ 2 * (((((anc6 k).1 : ℕ) : ℝ) / 6 - f.1) ^ 2 +
      ((((anc6 k).2 : ℕ) : ℝ) / 6 - f.2) ^ 2)) ≤ (Ld : ℝ) ^ 2 * (36 * (SC : ℝ) ^ 2 * r ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hL
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) hL]

inductive Ins3 where
  /-- an instruction of the exclusion engine (witness, empty, contraction, split) -/
  | I : Ins → Ins3
  /-- Lagrangian leaf with the given contacts -/
  | L : List Contact → Ins3
  /-- the box lies inside region `j` -/
  | R : ℕ → Ins3
  /-- facility `k`'s box is out of reach of anchor `k` -/
  | N : Fin 6 → Ins3

def regOK (regs : List Box6) (j : ℕ) (B : Box6) : Bool :=
  match regs[j]? with
  | some R => boxSub B R
  | none => false

/-- Stack machine; `T = Ln² SC²`, `D = Ld²`, `Tn = Ln²`, `Td = Ld²` precomputed. -/
def runG (T D Tn Td : ℕ) (regs : List Box6) : List Ins3 → List Box6 → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | .I (.W px py) :: rest, B :: stk => inQN px py && allFar T D B px py && runG T D Tn Td regs rest stk
  | .I (.E i) :: rest, B :: stk => emptyN (B.get i) && runG T D Tn Td regs rest stk
  | .I (.C i px py nb) :: rest, B :: stk =>
      inQN px py && othersFar T D B i px py && conValid T D (B.get i) px py nb &&
        runG T D Tn Td regs rest (B.set i nb :: stk)
  | .I (.S i ax m) :: rest, B :: stk =>
      runG T D Tn Td regs rest (B.set i (lowerPart (B.get i) ax m) ::
        B.set i (upperPart (B.get i) ax m) :: stk)
  | .L cs :: rest, B :: stk => leafF Tn Td B cs && runG T D Tn Td regs rest stk
  | .R j :: rest, B :: stk => regOK regs j B && runG T D Tn Td regs rest stk
  | .N k :: rest, B :: stk => ancFar T D k (B.get k) && runG T D Tn Td regs rest stk

theorem runG_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (Goal : (Fin 6 → RealPoint) → Prop)
    (regs : List Box6) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R) :
    ∀ (ins : List Ins3) (stk : List Box6),
      runG (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) regs ins stk = true →
      ∀ B ∈ stk, Good Ln Ld Goal B := by
  intro ins
  induction ins with
  | nil =>
      intro stk h B hB
      simp only [runG, List.isEmpty_iff] at h
      subst h
      simp at hB
  | cons I rest ih =>
      intro stk h
      cases stk with
      | nil => simp [runG] at h
      | cons B stk =>
        cases I with
        | R j =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hx, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · unfold regOK at hx
              cases hj : regs[j]? with
              | none => simp [hj] at hx
              | some R =>
                  simp only [hj] at hx
                  exact good_mono Ln Ld Goal B' R hx (hregs R (List.mem_of_getElem? hj))
            · exact ih stk hrest B' hB'
        | N k =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hn, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr hanc _
              exact (ancFar_sound Ln Ld k (B'.get k) hn (F k) (hF k) r hr (hanc k)).elim
            · exact ih stk hrest B' hB'
        | L cs =>
            simp only [runG, Bool.and_eq_true] at h
            obtain ⟨hl, hrest⟩ := h
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hB'
            · intro F hF r hr _ hcov
              exfalso
              have hLdR : (0 : ℝ) < (Ld : ℝ) := by exact_mod_cast hLd
              have hr' : r ^ 2 ≤ ((Ln ^ 2 : ℕ) : ℝ) / ((Ld ^ 2 : ℕ) : ℝ) := by
                push_cast
                rw [le_div_iff₀ (by positivity)]
                linarith
              exact leafF_sound (Ln ^ 2) (Ld ^ 2) (by positivity) B' cs hl F hF r hr' hcov
            · exact ih stk hrest B' hB'
        | I I0 =>
          cases I0 with
          | W px py =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨⟨hq, hfar⟩, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr _ hcov
                exfalso
                obtain ⟨i, hi⟩ := hcov _ (inQN_sound px py hq)
                have := allFar_sound Ln Ld B' px py hfar F hF r hr i
                linarith
              · exact ih stk hrest B' hB'
          | E i =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨he, hrest⟩ := h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr _ hcov
                exfalso
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                simp only [emptyN, Bool.or_eq_true, Nat.blt_eq] at he
                rcases he with he | he
                · have : ((B'.get i).x1 : ℝ) < (B'.get i).x0 := by exact_mod_cast he
                  linarith
                · have : ((B'.get i).y1 : ℝ) < (B'.get i).y0 := by exact_mod_cast he
                  linarith
              · exact ih stk hrest B' hB'
          | C i px py nb =>
              simp only [runG, Bool.and_eq_true] at h
              obtain ⟨⟨⟨hq, hoth⟩, hval⟩, hrest⟩ := h
              have hnew := ih _ hrest
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hanc hcov
                obtain ⟨j, hj⟩ := hcov _ (inQN_sound px py hq)
                by_cases hji : j = i
                · subst hji
                  have hin := conValid_sound Ln Ld hLd (B'.get j) px py nb hval (F j) (hF j) r hr hj
                  exact hnew _ List.mem_cons_self F (zIn_set B' j nb F hF hin) r hr hanc hcov
                · exfalso
                  have hc := othersFar_sound _ _ B' i px py hoth j hji
                  have := farN_sound Ln Ld px py (B'.get j) hc (F j) (hF j) r hr
                  linarith
              · exact hnew B' (List.mem_cons_of_mem _ hB')
          | S i ax m =>
              simp only [runG] at h
              have hnew := ih _ h
              intro B' hB'
              rcases List.mem_cons.mp hB' with rfl | hB'
              · intro F hF r hr hanc hcov
                obtain ⟨h0, h1, h2, h3⟩ := hF i
                cases ax with
                | false =>
                    rcases le_total (SC * (F i).1) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, hm, h2, h3⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨hm, h1, h2, h3⟩
                | true =>
                    rcases le_total (SC * (F i).2) (m : ℝ) with hm | hm
                    · apply hnew _ List.mem_cons_self F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, h2, hm⟩
                    · apply hnew _ (List.mem_cons_of_mem _ List.mem_cons_self) F _ r hr hanc hcov
                      exact zIn_set B' i _ F hF ⟨h0, h1, hm, h3⟩
              · exact hnew B' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB'))

/-! ## Packed encoding of localization certificates

Tag (4 bits): 0 witness, 1 empty, 2 contraction, 3/4 split on x/y, 5 region,
6 anchor, 7 Lagrangian leaf.  Fields are 32-bit (`fld`) except facility
indices (3 bits).  A Lagrangian leaf stores its contact count (8 bits) and
then 64 bits per contact: kind (2), three facilities (3 each), side (2),
owner (3), weight (48). -/

def fld3 (n off : ℕ) : ℕ := Nat.land (Nat.shiftRight n off) 7

def decC (n : ℕ) : Contact :=
  ⟨Nat.land n 3, fac (fld3 n 2), fac (fld3 n 5), fac (fld3 n 8), Nat.land (Nat.shiftRight n 11) 3,
   fac (fld3 n 13), Nat.shiftRight n 16⟩

def decL : ℕ → ℕ → List Contact
  | _, 0 => []
  | n, k + 1 => decC (Nat.land n 18446744073709551615) :: decL (Nat.shiftRight n 64) k

def decode3 (n : ℕ) : Ins3 :=
  match Nat.land n 15 with
  | 0 => .I (.W (fld n 4) (fld n 36))
  | 1 => .I (.E (fac (fld3 n 4)))
  | 2 => .I (.C (fac (fld3 n 4)) (fld n 7) (fld n 39) ⟨fld n 71, fld n 103, fld n 135, fld n 167⟩)
  | 3 => .I (.S (fac (fld3 n 4)) false (fld n 7))
  | 4 => .I (.S (fac (fld3 n 4)) true (fld n 7))
  | 5 => .R (fld n 4)
  | 6 => .N (fac (fld3 n 4))
  | _ => .L (decL (Nat.shiftRight n 12) (Nat.land (Nat.shiftRight n 4) 255))

/-- Packed runner (soundness is that of `runG`, for any decoded list). -/
def runP3 (T D Tn Td : ℕ) (regs : List Box6) (ins : List ℕ) (stk : List Box6) : Bool :=
  runG T D Tn Td regs (ins.map decode3) stk

theorem runP3_sound (Ln Ld : ℕ) (hLd : 0 < Ld) (Goal : (Fin 6 → RealPoint) → Prop)
    (regs : List Box6) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R) (ins : List ℕ) (B : Box6)
    (h : runP3 (Ln ^ 2 * SC ^ 2) (Ld ^ 2) (Ln ^ 2) (Ld ^ 2) regs ins [B] = true) :
    Good Ln Ld Goal B :=
  runG_sound Ln Ld hLd Goal regs hregs _ [B] h B List.mem_cons_self


#print axioms run2_sound
#print axioms lower_bound_of_seg
#print axioms leafF_sound
#print axioms runG_sound
#print axioms runP3_sound

end P6X
