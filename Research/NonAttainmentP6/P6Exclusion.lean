import Mathlib

/-!
# P6Exclusion: kernel-checked exclusion branch-and-bound over six-center
# configurations (lower bounds on the optimal covering radius R6*)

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

end P6X
