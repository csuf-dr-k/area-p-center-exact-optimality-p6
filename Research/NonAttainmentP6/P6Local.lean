import Mathlib

/-!
# P6Local: generic algebra for matrix-form Lagrangian local certificates

Vectors are `Fin 12 → ℝ` (displacements of the six facilities), matrices are
`Fin 12 → Fin 12 → ℝ`.  This file proves, once and for all:

* Cauchy–Schwarz for `dot`, and the bound |dot u x| ≤ a ρ;
* a Gershgorin-type bound |xᵀ T x| ≤ s |x|² for symmetric T with row sums ≤ s;
* an LDLᵀ-with-residual positive-definiteness certificate;
* the expansion inequality for the squared distance between a witness
  w = v + A x + ½ (xᵀT x) and a facility, with the quartic term dropped and
  the cubic term bounded.

Only small rational data (12×12 matrices) will be checked by the kernel.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace P6L

open Finset

abbrev V := Fin 12 → ℝ
abbrev Mat := Fin 12 → Fin 12 → ℝ

def dot (u x : V) : ℝ := ∑ i, u i * x i
def nsq (x : V) : ℝ := ∑ i, x i ^ 2
def qf (M : Mat) (x : V) : ℝ := ∑ i, ∑ j, M i j * x i * x j

theorem nsq_nonneg (x : V) : 0 ≤ nsq x := by
  unfold nsq
  positivity

theorem sq_le_nsq (x : V) (i : Fin 12) : x i ^ 2 ≤ nsq x := by
  unfold nsq
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem dot_sq_le (u x : V) : (dot u x) ^ 2 ≤ nsq u * nsq x := by
  unfold dot nsq
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_dot_le (u x : V) (a ρ : ℝ) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hu : nsq u ≤ a ^ 2) (hx : nsq x ≤ ρ ^ 2) : |dot u x| ≤ a * ρ := by
  have h1 : (dot u x) ^ 2 ≤ (a * ρ) ^ 2 := by
    calc (dot u x) ^ 2 ≤ nsq u * nsq x := dot_sq_le u x
      _ ≤ a ^ 2 * ρ ^ 2 := mul_le_mul hu hx (nsq_nonneg _) (sq_nonneg _)
      _ = (a * ρ) ^ 2 := by ring
  have h2 := abs_le_of_sq_le_sq' h1 (mul_nonneg ha hρ)
  exact abs_le.mpr h2

/-- |x_i x_j| ≤ (x_i² + x_j²)/2. -/
theorem abs_mul_le_half (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- Gershgorin-type bound for symmetric matrices. -/
theorem abs_qf_le (T : Mat) (hT : ∀ i j, T i j = T j i) (s : ℝ)
    (hs : ∀ i, ∑ j, |T i j| ≤ s) (x : V) : |qf T x| ≤ s * nsq x := by
  unfold qf
  have h1 : |∑ i, ∑ j, T i j * x i * x j| ≤ ∑ i, ∑ j, |T i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_half _ _) (abs_nonneg _)
  have h2 : ∑ i, ∑ j, |T i j| * ((x i ^ 2 + x j ^ 2) / 2) =
      ∑ i, x i ^ 2 * ∑ j, |T i j| := by
    have e1 : ∑ i, ∑ j, |T i j| * ((x i ^ 2 + x j ^ 2) / 2) =
        (∑ i, ∑ j, |T i j| * x i ^ 2) / 2 + (∑ i, ∑ j, |T i j| * x j ^ 2) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∑ i, ∑ j, |T i j| * x j ^ 2 = ∑ i, ∑ j, |T i j| * x i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hT j i]
    rw [e1, e2]
    have : ∀ i, ∑ j, |T i j| * x i ^ 2 = x i ^ 2 * ∑ j, |T i j| := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this]
    ring
  have h3 : ∑ i, x i ^ 2 * ∑ j, |T i j| ≤ ∑ i, x i ^ 2 * s :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (sq_nonneg _)
  calc |∑ i, ∑ j, T i j * x i * x j| ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑ i, x i ^ 2 * s := h3
    _ = s * nsq x := by unfold nsq; rw [← Finset.sum_mul]; ring

/-- Crude bound used for tiny residual matrices. -/
theorem abs_qf_le_crude (R : Mat) (x : V) :
    |qf R x| ≤ (∑ i, ∑ j, |R i j|) * nsq x := by
  unfold qf
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_mul]
  have hi := sq_le_nsq x i
  have hj := sq_le_nsq x j
  nlinarith [abs_mul_le_half (x i) (x j), abs_mul (x i) (x j), sq_abs (x i), sq_abs (x j)]

theorem qf_outer (u x : V) : qf (fun i j => u i * u j) x = (dot u x) ^ 2 := by
  unfold qf dot
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem qf_lin (a b : ℝ) (M N : Mat) (x : V) :
    qf (fun i j => a * M i j + b * N i j) x = a * qf M x + b * qf N x := by
  unfold qf
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem qf_diag (c : ℝ) (x : V) :
    qf (fun i j => if i = j then c else 0) x = c * nsq x := by
  unfold qf nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem qf_ldl (L : Mat) (D : V) (x : V) :
    qf (fun i j => ∑ k, L i k * D k * L j k) x = ∑ k, D k * (∑ i, L i k * x i) ^ 2 := by
  unfold qf
  calc ∑ i, ∑ j, (∑ k, L i k * D k * L j k) * x i * x j
      = ∑ i, ∑ k, ∑ j, D k * (L i k * x i) * (L j k * x j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ j, (∑ k, L i k * D k * L j k) * x i * x j =
            ∑ k, D k * (L i k * x i) * (L j k * x j) := by
          intro j
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp only [this]
        exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, D k * (L i k * x i) * (L j k * x j) := Finset.sum_comm
    _ = ∑ k, D k * (∑ i, L i k * x i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- POSITIVE-DEFINITENESS CERTIFICATE: if M = λI + L D Lᵀ + R with D ≥ 0 and
    Σ|R_ij| ≤ ε, then xᵀMx ≥ (λ − ε)|x|². -/
theorem qf_lower_of_ldl (M L : Mat) (D : V) (R : Mat) (lam eps : ℝ)
    (hM : ∀ i j, M i j = (if i = j then lam else 0) + (∑ k, L i k * D k * L j k) + R i j)
    (hD : ∀ k, 0 ≤ D k) (hR : ∑ i, ∑ j, |R i j| ≤ eps) (x : V) :
    (lam - eps) * nsq x ≤ qf M x := by
  have hsplit : qf M x = lam * nsq x + ∑ k, D k * (∑ i, L i k * x i) ^ 2 + qf R x := by
    have e : qf M x = qf (fun i j => (if i = j then lam else 0)) x +
        qf (fun i j => ∑ k, L i k * D k * L j k) x + qf R x := by
      unfold qf
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM i j]
      ring
    rw [e, qf_diag, qf_ldl]
  have hpos : 0 ≤ ∑ k, D k * (∑ i, L i k * x i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)
  have hR' := abs_qf_le_crude R x
  have hn := nsq_nonneg x
  have : -(eps * nsq x) ≤ qf R x := by
    have := neg_abs_le (qf R x)
    nlinarith
  rw [hsplit]
  nlinarith

/-- EXPANSION INEQUALITY for one witness/facility pair: with
    e_c = a_c + dot l_c x + (qf T_c x)/2,
    e_0² + e_1² ≥ |a|² + 2(a·(l x)) + [(l_0 x)² + (l_1 x)² + a_0 x T_0 x + a_1 x T_1 x]
                  − (|l_0 x||x T_0 x| + |l_1 x||x T_1 x|). -/
theorem sq_err_lower (a0 a1 : ℝ) (l0 l1 : V) (T0 T1 : Mat) (x : V) :
    (a0 ^ 2 + a1 ^ 2) + 2 * (a0 * dot l0 x + a1 * dot l1 x) +
      ((dot l0 x) ^ 2 + (dot l1 x) ^ 2 + a0 * qf T0 x + a1 * qf T1 x) -
      (|dot l0 x| * |qf T0 x| + |dot l1 x| * |qf T1 x|) ≤
    (a0 + dot l0 x + qf T0 x / 2) ^ 2 + (a1 + dot l1 x + qf T1 x / 2) ^ 2 := by
  have h0 : -(|dot l0 x| * |qf T0 x|) ≤ dot l0 x * qf T0 x := by
    rw [← abs_mul]; exact neg_abs_le _
  have h1 : -(|dot l1 x| * |qf T1 x|) ≤ dot l1 x * qf T1 x := by
    rw [← abs_mul]; exact neg_abs_le _
  nlinarith [sq_nonneg (qf T0 x), sq_nonneg (qf T1 x)]

/-! ## Geometry: witnesses, configurations and the per-pair lower bound -/

abbrev RealPoint := ℝ × ℝ

def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

/-- Coordinate index of facility m, axis c (0 = x, 1 = y). -/
def idx (m : Fin 6) (c : Fin 2) : Fin 12 := ⟨2 * m.val + c.val, by omega⟩

/-- Configuration displaced from the reference `Fr` by x. -/
def cfg (Fr : Fin 6 → ℚ × ℚ) (x : V) : Fin 6 → RealPoint :=
  fun m => (((Fr m).1 : ℝ) + x (idx m 0), ((Fr m).2 : ℝ) + x (idx m 1))

/-- Witness moving to second order with the displacement. -/
structure Wit where
  v0 : ℚ
  v1 : ℚ
  A0 : Fin 12 → ℚ
  A1 : Fin 12 → ℚ
  T0 : Fin 12 → Fin 12 → ℚ
  T1 : Fin 12 → Fin 12 → ℚ

def cV (u : Fin 12 → ℚ) : V := fun i => (u i : ℝ)
def cM (M : Fin 12 → Fin 12 → ℚ) : Mat := fun i j => (M i j : ℝ)

noncomputable def wpt (w : Wit) (x : V) : RealPoint :=
  ((w.v0 : ℝ) + dot (cV w.A0) x + qf (cM w.T0) x / 2,
   (w.v1 : ℝ) + dot (cV w.A1) x + qf (cM w.T1) x / 2)

def unitQ (k : Fin 12) : Fin 12 → ℚ := fun i => if i = k then 1 else 0

theorem dot_unit (k : Fin 12) (x : V) : dot (cV (unitQ k)) x = x k := by
  unfold dot cV unitQ
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem dot_sub (u w : Fin 12 → ℚ) (x : V) :
    dot (cV (fun i => u i - w i)) x = dot (cV u) x - dot (cV w) x := by
  unfold dot cV
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- Error-vector data of witness w against facility m of the reference. -/
def lvec (w : Wit) (m : Fin 6) (c : Fin 2) : Fin 12 → ℚ :=
  fun i => (if c = 0 then w.A0 i else w.A1 i) - unitQ (idx m c) i

def avec (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) (c : Fin 2) : ℚ :=
  if c = 0 then w.v0 - (Fr m).1 else w.v1 - (Fr m).2

theorem sqDist_wit (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) (x : V) :
    sqDist (wpt w x) (cfg Fr x m) =
      ((avec w Fr m 0 : ℝ) + dot (cV (lvec w m 0)) x + qf (cM w.T0) x / 2) ^ 2 +
      ((avec w Fr m 1 : ℝ) + dot (cV (lvec w m 1)) x + qf (cM w.T1) x / 2) ^ 2 := by
  have h0 : dot (cV (lvec w m 0)) x = dot (cV w.A0) x - x (idx m 0) := by
    rw [← dot_unit (idx m 0) x, ← dot_sub]
    rfl
  have h1 : dot (cV (lvec w m 1)) x = dot (cV w.A1) x - x (idx m 1) := by
    rw [← dot_unit (idx m 1) x, ← dot_sub]
    rfl
  rw [h0, h1]
  simp only [sqDist, wpt, cfg, avec]
  push_cast
  ring

/-! ## Per-pair lower bound -/

def Cq (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) : ℚ :=
  avec w Fr m 0 ^ 2 + avec w Fr m 1 ^ 2

def Gq (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) : Fin 12 → ℚ :=
  fun i => 2 * (avec w Fr m 0 * lvec w m 0 i + avec w Fr m 1 * lvec w m 1 i)

def Nq (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) : Fin 12 → Fin 12 → ℚ :=
  fun i j => lvec w m 0 i * lvec w m 0 j + lvec w m 1 i * lvec w m 1 j +
    avec w Fr m 0 * w.T0 i j + avec w Fr m 1 * w.T1 i j

theorem dot_Gq (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) (x : V) :
    dot (cV (Gq w Fr m)) x = 2 * ((avec w Fr m 0 : ℝ) * dot (cV (lvec w m 0)) x +
      (avec w Fr m 1 : ℝ) * dot (cV (lvec w m 1)) x) := by
  unfold dot cV Gq
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem qf_Nq (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) (x : V) :
    qf (cM (Nq w Fr m)) x = (dot (cV (lvec w m 0)) x) ^ 2 + (dot (cV (lvec w m 1)) x) ^ 2 +
      (avec w Fr m 0 : ℝ) * qf (cM w.T0) x + (avec w Fr m 1 : ℝ) * qf (cM w.T1) x := by
  rw [← qf_outer, ← qf_outer]
  unfold qf cM cV Nq
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- PER-PAIR LOWER BOUND on the ball nsq x ≤ ρ². -/
theorem pair_lower (w : Wit) (Fr : Fin 6 → ℚ × ℚ) (m : Fin 6) (x : V) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hx : nsq x ≤ ρ ^ 2) (α0 α1 s0 s1 : ℚ) (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1)
    (hl0 : nsq (cV (lvec w m 0)) ≤ (α0 : ℝ) ^ 2) (hl1 : nsq (cV (lvec w m 1)) ≤ (α1 : ℝ) ^ 2)
    (hT0 : ∀ i j, w.T0 i j = w.T0 j i) (hT1 : ∀ i j, w.T1 i j = w.T1 j i)
    (hs0 : ∀ i, ∑ j, |w.T0 i j| ≤ s0) (hs1 : ∀ i, ∑ j, |w.T1 i j| ≤ s1) :
    (Cq w Fr m : ℝ) + dot (cV (Gq w Fr m)) x + qf (cM (Nq w Fr m)) x -
      ((α0 * s0 + α1 * s1 : ℚ) : ℝ) * ρ * nsq x ≤ sqDist (wpt w x) (cfg Fr x m) := by
  rw [sqDist_wit, dot_Gq, qf_Nq]
  have hlow := sq_err_lower (avec w Fr m 0 : ℝ) (avec w Fr m 1 : ℝ) (cV (lvec w m 0))
    (cV (lvec w m 1)) (cM w.T0) (cM w.T1) x
  have hd0 := abs_dot_le (cV (lvec w m 0)) x α0 ρ (by exact_mod_cast hα0) hρ hl0 hx
  have hd1 := abs_dot_le (cV (lvec w m 1)) x α1 ρ (by exact_mod_cast hα1) hρ hl1 hx
  have hq0 := abs_qf_le (cM w.T0) (fun i j => by simp only [cM]; rw [hT0 i j]) (s0 : ℝ)
    (fun i => by have := hs0 i; simp only [cM]; exact_mod_cast this) x
  have hq1 := abs_qf_le (cM w.T1) (fun i j => by simp only [cM]; rw [hT1 i j]) (s1 : ℝ)
    (fun i => by have := hs1 i; simp only [cM]; exact_mod_cast this) x
  have hn := nsq_nonneg x
  have c0 : |dot (cV (lvec w m 0)) x| * |qf (cM w.T0) x| ≤ ((α0 : ℝ) * ρ) * ((s0 : ℝ) * nsq x) :=
    mul_le_mul hd0 hq0 (abs_nonneg _) (by positivity)
  have c1 : |dot (cV (lvec w m 1)) x| * |qf (cM w.T1) x| ≤ ((α1 : ℝ) * ρ) * ((s1 : ℝ) * nsq x) :=
    mul_le_mul hd1 hq1 (abs_nonneg _) (by positivity)
  simp only [Cq]
  push_cast
  nlinarith [hlow, c0, c1]

/-! ## Linearity over weighted sums -/

theorem dot_wsum (μ : Fin 12 → ℚ) (G : Fin 12 → Fin 12 → ℚ) (x : V) :
    dot (cV (fun i => ∑ k, μ k * G k i)) x = ∑ k, (μ k : ℝ) * dot (cV (G k)) x := by
  unfold dot cV
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem qf_wsum (μ : Fin 12 → ℚ) (N : Fin 12 → Fin 12 → Fin 12 → ℚ) (x : V) :
    qf (cM (fun i j => ∑ k, μ k * N k i j)) x = ∑ k, (μ k : ℝ) * qf (cM (N k)) x := by
  unfold qf cM
  push_cast
  have e : ∀ i j, (∑ k, (μ k : ℝ) * (N k i j : ℝ)) * x i * x j =
      ∑ k, (μ k : ℝ) * ((N k i j : ℝ) * x i * x j) := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  calc ∑ i, ∑ j, ∑ k, (μ k : ℝ) * ((N k i j : ℝ) * x i * x j)
      = ∑ i, ∑ k, ∑ j, (μ k : ℝ) * ((N k i j : ℝ) * x i * x j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (μ k : ℝ) * ((N k i j : ℝ) * x i * x j) := Finset.sum_comm
    _ = ∑ k, (μ k : ℝ) * ∑ i, ∑ j, (N k i j : ℝ) * x i * x j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-! ## Local certificate data, checker and soundness -/

structure LocalCert where
  Fr : Fin 6 → ℚ × ℚ
  wit : Fin 12 → Wit
  own : Fin 12 → Fin 6
  mu : Fin 12 → ℚ
  rho : ℚ
  alpha : Fin 12 → Fin 6 → Fin 2 → ℚ
  s : Fin 12 → Fin 2 → ℚ
  kap : Fin 12 → ℚ
  beta : Fin 12 → Fin 6 → ℚ
  nu : Fin 12 → Fin 6 → ℚ
  Del : Fin 12 → ℚ
  aw : Fin 12 → Fin 2 → ℚ
  L : Fin 12 → Fin 12 → ℚ
  D : Fin 12 → ℚ
  lam : ℚ
  eps : ℚ
  betaG : ℚ

def nsqQ (u : Fin 12 → ℚ) : ℚ := ∑ i, u i ^ 2

def Tc (w : Wit) (c : Fin 2) : Fin 12 → Fin 12 → ℚ := if c = 0 then w.T0 else w.T1
def Ac (w : Wit) (c : Fin 2) : Fin 12 → ℚ := if c = 0 then w.A0 else w.A1
def vc (w : Wit) (c : Fin 2) : ℚ := if c = 0 then w.v0 else w.v1

def LocalCert.Ntot (P : LocalCert) : Fin 12 → Fin 12 → ℚ :=
  fun i j => ∑ k, P.mu k * Nq (P.wit k) P.Fr (P.own k) i j
def LocalCert.Gtot (P : LocalCert) : Fin 12 → ℚ :=
  fun i => ∑ k, P.mu k * Gq (P.wit k) P.Fr (P.own k) i
def LocalCert.Ctot (P : LocalCert) : ℚ := ∑ k, P.mu k * Cq (P.wit k) P.Fr (P.own k)
def LocalCert.Dtot (P : LocalCert) : ℚ := ∑ k, P.mu k * P.Del k
def LocalCert.Ktot (P : LocalCert) : ℚ := ∑ k, P.mu k * P.kap k
def LocalCert.Res (P : LocalCert) : Fin 12 → Fin 12 → ℚ :=
  fun i j => P.Ntot i j - (if i = j then P.lam else 0) - ∑ k, P.L i k * P.D k * P.L j k

/-- The Boolean checker (all rational arithmetic). -/
def LocalCert.check (P : LocalCert) : Bool :=
  decide (0 ≤ P.rho) &&
  (List.finRange 12).all (fun k =>
    decide (0 ≤ P.mu k) && decide (0 ≤ P.Del k) &&
    (List.finRange 2).all (fun c =>
      decide (0 ≤ P.aw k c) && decide (nsqQ (Ac (P.wit k) c) ≤ P.aw k c ^ 2) &&
      decide (0 ≤ vc (P.wit k) c - P.aw k c * P.rho - P.s k c * P.rho ^ 2 / 2) &&
      decide (vc (P.wit k) c + P.aw k c * P.rho + P.s k c * P.rho ^ 2 / 2 ≤ 1) &&
      (List.finRange 12).all (fun i =>
        decide (∑ j, |Tc (P.wit k) c i j| ≤ P.s k c) &&
        (List.finRange 12).all (fun j => decide (Tc (P.wit k) c i j = Tc (P.wit k) c j i)))) &&
    (List.finRange 6).all (fun m =>
      decide (0 ≤ P.alpha k m 0) && decide (0 ≤ P.alpha k m 1) &&
      decide (nsqQ (lvec (P.wit k) m 0) ≤ P.alpha k m 0 ^ 2) &&
      decide (nsqQ (lvec (P.wit k) m 1) ≤ P.alpha k m 1 ^ 2) &&
      decide (P.alpha k m 0 * P.s k 0 + P.alpha k m 1 * P.s k 1 ≤ P.kap k) &&
      decide (0 ≤ P.beta k m) &&
      decide (nsqQ (fun i => Gq (P.wit k) P.Fr (P.own k) i - Gq (P.wit k) P.Fr m i) ≤ P.beta k m ^ 2) &&
      decide (∑ i, ∑ j, |Nq (P.wit k) P.Fr (P.own k) i j - Nq (P.wit k) P.Fr m i j| ≤ P.nu k m) &&
      decide (Cq (P.wit k) P.Fr (P.own k) - Cq (P.wit k) P.Fr m + P.beta k m * P.rho +
        P.nu k m * P.rho ^ 2 ≤ P.Del k))) &&
  decide (∑ k, P.mu k = 1) &&
  (List.finRange 12).all (fun k => decide (0 ≤ P.D k)) &&
  decide (∑ i, ∑ j, |P.Res i j| ≤ P.eps) &&
  decide (0 ≤ P.betaG) && decide (nsqQ P.Gtot ≤ P.betaG ^ 2)

theorem nsq_cV (u : Fin 12 → ℚ) : nsq (cV u) = ((nsqQ u : ℚ) : ℝ) := by
  unfold nsq nsqQ cV
  push_cast
  rfl

theorem check_spec (P : LocalCert) (h : P.check = true) :
    0 ≤ P.rho ∧
    (∀ k, 0 ≤ P.mu k ∧ 0 ≤ P.Del k ∧
      (∀ c, 0 ≤ P.aw k c ∧ nsqQ (Ac (P.wit k) c) ≤ P.aw k c ^ 2 ∧
        0 ≤ vc (P.wit k) c - P.aw k c * P.rho - P.s k c * P.rho ^ 2 / 2 ∧
        vc (P.wit k) c + P.aw k c * P.rho + P.s k c * P.rho ^ 2 / 2 ≤ 1 ∧
        (∀ i, ∑ j, |Tc (P.wit k) c i j| ≤ P.s k c ∧
          ∀ j, Tc (P.wit k) c i j = Tc (P.wit k) c j i)) ∧
      (∀ m, 0 ≤ P.alpha k m 0 ∧ 0 ≤ P.alpha k m 1 ∧
        nsqQ (lvec (P.wit k) m 0) ≤ P.alpha k m 0 ^ 2 ∧
        nsqQ (lvec (P.wit k) m 1) ≤ P.alpha k m 1 ^ 2 ∧
        P.alpha k m 0 * P.s k 0 + P.alpha k m 1 * P.s k 1 ≤ P.kap k ∧
        0 ≤ P.beta k m ∧
        nsqQ (fun i => Gq (P.wit k) P.Fr (P.own k) i - Gq (P.wit k) P.Fr m i) ≤ P.beta k m ^ 2 ∧
        ∑ i, ∑ j, |Nq (P.wit k) P.Fr (P.own k) i j - Nq (P.wit k) P.Fr m i j| ≤ P.nu k m ∧
        Cq (P.wit k) P.Fr (P.own k) - Cq (P.wit k) P.Fr m + P.beta k m * P.rho +
          P.nu k m * P.rho ^ 2 ≤ P.Del k)) ∧
    ∑ k, P.mu k = 1 ∧ (∀ k, 0 ≤ P.D k) ∧ ∑ i, ∑ j, |P.Res i j| ≤ P.eps ∧
    0 ≤ P.betaG ∧ nsqQ P.Gtot ≤ P.betaG ^ 2 := by
  simp only [LocalCert.check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, fun k => ?_, h3, h4, h5, h6, h7⟩
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h2 k
  refine ⟨ha, hb, fun c => ?_, fun m => ?_⟩
  · obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := hc c
    exact ⟨e1, e2, e3, e4, fun i => ⟨(e5 i).1, (e5 i).2⟩⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩, f7⟩, f8⟩, f9⟩ := hd m
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩

theorem qf_sub (M N : Fin 12 → Fin 12 → ℚ) (x : V) :
    qf (cM (fun i j => M i j - N i j)) x = qf (cM M) x - qf (cM N) x := by
  unfold qf cM
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem coord_in_unit (v aw s : ℚ) (ρ : ℝ) (A : Fin 12 → ℚ) (T : Fin 12 → Fin 12 → ℚ) (x : V)
    (hρ : 0 ≤ ρ) (hx : nsq x ≤ ρ ^ 2) (haw : 0 ≤ aw) (hA : nsqQ A ≤ aw ^ 2)
    (hT : ∀ i j, T i j = T j i) (hs : ∀ i, ∑ j, |T i j| ≤ s)
    (hlo : 0 ≤ (v : ℝ) - aw * ρ - s * ρ ^ 2 / 2) (hhi : (v : ℝ) + aw * ρ + s * ρ ^ 2 / 2 ≤ 1) :
    0 ≤ (v : ℝ) + dot (cV A) x + qf (cM T) x / 2 ∧ (v : ℝ) + dot (cV A) x + qf (cM T) x / 2 ≤ 1 := by
  have hd := abs_dot_le (cV A) x aw ρ (by exact_mod_cast haw) hρ
    (by rw [nsq_cV]; exact_mod_cast hA) hx
  have hq := abs_qf_le (cM T) (fun i j => by simp only [cM]; rw [hT i j]) (s : ℝ)
    (fun i => by have := hs i; simp only [cM]; exact_mod_cast this) x
  have hs0 : (0 : ℝ) ≤ s := by
    have := hs 0
    have h0 : (0 : ℚ) ≤ ∑ j, |T 0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    exact_mod_cast le_trans h0 this
  have hq' : |qf (cM T) x| ≤ s * ρ ^ 2 := le_trans hq (mul_le_mul_of_nonneg_left hx hs0)
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  obtain ⟨q1, q2⟩ := abs_le.mp hq'
  constructor <;> nlinarith

/-- SOUNDNESS OF A LOCAL CERTIFICATE: every configuration in the ball of radius
    ρ around the reference that covers the closed unit square at radius r obeys
    r² ≥ (C − Δ) − β_G ρ + (λ − ε − κ ρ)|x|². -/
theorem LocalCert.sound (P : LocalCert) (hP : P.check = true) (x : V)
    (hx : nsq x ≤ (P.rho : ℝ) ^ 2) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (cfg P.Fr x m) ≤ r ^ 2) :
    ((P.Ctot - P.Dtot : ℚ) : ℝ) - (P.betaG : ℝ) * P.rho +
      (((P.lam - P.eps : ℚ) : ℝ) - (P.Ktot : ℝ) * P.rho) * nsq x ≤ r ^ 2 := by
  obtain ⟨hρ, hk, hmu1, hD, hRes, hbG, hG⟩ := check_spec P hP
  have hρR : (0 : ℝ) ≤ P.rho := by exact_mod_cast hρ
  have hn := nsq_nonneg x
  have hB : ∀ k, (Cq (P.wit k) P.Fr (P.own k) : ℝ) + dot (cV (Gq (P.wit k) P.Fr (P.own k))) x +
      qf (cM (Nq (P.wit k) P.Fr (P.own k))) x - (P.kap k : ℝ) * P.rho * nsq x - P.Del k ≤ r ^ 2 := by
    intro k
    obtain ⟨_, _, hc, hm⟩ := hk k
    obtain ⟨a1, a2, a3, a4, a5⟩ := hc 0
    obtain ⟨b1, b2, b3, b4, b5⟩ := hc 1
    have hw : inUnitSquare (wpt (P.wit k) x) := by
      have c0 := coord_in_unit (P.wit k).v0 (P.aw k 0) (P.s k 0) P.rho (P.wit k).A0 (P.wit k).T0 x
        hρR hx a1 (by simpa [Ac] using a2) (fun i j => by simpa [Tc] using (a5 i).2 j)
        (fun i => by simpa [Tc] using (a5 i).1) (by have h := (Rat.cast_le (K := ℝ)).mpr a3; push_cast at h; simpa [vc] using h)
        (by have h := (Rat.cast_le (K := ℝ)).mpr a4; push_cast at h; simpa [vc] using h)
      have c1 := coord_in_unit (P.wit k).v1 (P.aw k 1) (P.s k 1) P.rho (P.wit k).A1 (P.wit k).T1 x
        hρR hx b1 (by simpa [Ac] using b2) (fun i j => by simpa [Tc] using (b5 i).2 j)
        (fun i => by simpa [Tc] using (b5 i).1) (by have h := (Rat.cast_le (K := ℝ)).mpr b3; push_cast at h; simpa [vc] using h)
        (by have h := (Rat.cast_le (K := ℝ)).mpr b4; push_cast at h; simpa [vc] using h)
      exact ⟨c0.1, c0.2, c1.1, c1.2⟩
    obtain ⟨m, hmcov⟩ := hcov _ hw
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hm m
    have hpl := pair_lower (P.wit k) P.Fr m x P.rho hρR hx (P.alpha k m 0) (P.alpha k m 1)
      (P.s k 0) (P.s k 1) f1 f2 (by rw [nsq_cV]; exact_mod_cast f3) (by rw [nsq_cV]; exact_mod_cast f4)
      (fun i j => by simpa [Tc] using (a5 i).2 j) (fun i j => by simpa [Tc] using (b5 i).2 j)
      (fun i => by simpa [Tc] using (a5 i).1) (fun i => by simpa [Tc] using (b5 i).1)
    have hdG := abs_dot_le (cV (fun i => Gq (P.wit k) P.Fr (P.own k) i - Gq (P.wit k) P.Fr m i)) x
      (P.beta k m) P.rho (by exact_mod_cast f6) hρR (by rw [nsq_cV]; exact_mod_cast f7) hx
    rw [dot_sub] at hdG
    have hdN := abs_qf_le_crude (cM (fun i j => Nq (P.wit k) P.Fr (P.own k) i j - Nq (P.wit k) P.Fr m i j)) x
    rw [qf_sub] at hdN
    have hnu : (∑ i, ∑ j, |cM (fun i j => Nq (P.wit k) P.Fr (P.own k) i j - Nq (P.wit k) P.Fr m i j) i j|)
        ≤ (P.nu k m : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr f8
      push_cast at this
      simpa [cM] using this
    have hdN' := le_trans hdN (mul_le_mul_of_nonneg_right hnu hn)
    have hkap : ((P.alpha k m 0 * P.s k 0 + P.alpha k m 1 * P.s k 1 : ℚ) : ℝ) ≤ P.kap k := by
      exact_mod_cast f5
    have hC : ((Cq (P.wit k) P.Fr (P.own k) - Cq (P.wit k) P.Fr m + P.beta k m * P.rho +
        P.nu k m * P.rho ^ 2 : ℚ) : ℝ) ≤ P.Del k := by exact_mod_cast f9
    push_cast at hC
    obtain ⟨g1, g2⟩ := abs_le.mp hdG
    obtain ⟨n1, n2⟩ := abs_le.mp hdN'
    have hnx : (P.nu k m : ℝ) * nsq x ≤ (P.nu k m : ℝ) * (P.rho : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ P.nu k m := le_trans (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => abs_nonneg _) hnu
      exact mul_le_mul_of_nonneg_left hx this
    have hkx : ((P.alpha k m 0 * P.s k 0 + P.alpha k m 1 * P.s k 1 : ℚ) : ℝ) * P.rho * nsq x ≤
        (P.kap k : ℝ) * P.rho * nsq x := by
      apply mul_le_mul_of_nonneg_right _ hn
      exact mul_le_mul_of_nonneg_right hkap hρR
    linarith [hpl, hmcov, g2, n2, hnx, hkx, hC]
  -- weighted sum over contacts
  have hmu : ∀ k, (0 : ℝ) ≤ P.mu k := fun k => by exact_mod_cast (hk k).1
  have hsum : ∑ k, (P.mu k : ℝ) * ((Cq (P.wit k) P.Fr (P.own k) : ℝ) +
      dot (cV (Gq (P.wit k) P.Fr (P.own k))) x + qf (cM (Nq (P.wit k) P.Fr (P.own k))) x -
      (P.kap k : ℝ) * P.rho * nsq x - P.Del k) ≤ ∑ k, (P.mu k : ℝ) * r ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (hmu k)
  have hone : ∑ k, (P.mu k : ℝ) = 1 := by exact_mod_cast hmu1
  have hr : ∑ k, (P.mu k : ℝ) * r ^ 2 = r ^ 2 := by rw [← Finset.sum_mul, hone, one_mul]
  have hlin : ∑ k, (P.mu k : ℝ) * ((Cq (P.wit k) P.Fr (P.own k) : ℝ) +
      dot (cV (Gq (P.wit k) P.Fr (P.own k))) x + qf (cM (Nq (P.wit k) P.Fr (P.own k))) x -
      (P.kap k : ℝ) * P.rho * nsq x - P.Del k) =
      ((P.Ctot - P.Dtot : ℚ) : ℝ) + dot (cV P.Gtot) x + qf (cM P.Ntot) x -
        (P.Ktot : ℝ) * P.rho * nsq x := by
    rw [show cV P.Gtot = cV (fun i => ∑ k, P.mu k * Gq (P.wit k) P.Fr (P.own k) i) from rfl, dot_wsum,
      show cM P.Ntot = cM (fun i j => ∑ k, P.mu k * Nq (P.wit k) P.Fr (P.own k) i j) from rfl, qf_wsum]
    simp only [LocalCert.Ctot, LocalCert.Dtot, LocalCert.Ktot]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- positive definiteness of the total quadratic form
  have hpsd := qf_lower_of_ldl (cM P.Ntot) (cM P.L) (cV P.D) (cM P.Res) (P.lam : ℝ) (P.eps : ℝ)
    (fun i j => by
      simp only [cM, cV, LocalCert.Res]
      push_cast
      split_ifs <;> simp)
    (fun k => by simp only [cV]; exact_mod_cast hD k)
    (by
      have := (Rat.cast_le (K := ℝ)).mpr hRes
      push_cast at this
      simpa [cM] using this) x
  have hGd := abs_dot_le (cV P.Gtot) x P.betaG P.rho (by exact_mod_cast hbG) hρR
    (by rw [nsq_cV]; exact_mod_cast hG) hx
  obtain ⟨gg1, _⟩ := abs_le.mp hGd
  rw [hlin, hr] at hsum
  have hexp : (((P.lam - P.eps : ℚ) : ℝ) - (P.Ktot : ℝ) * P.rho) * nsq x =
      ((P.lam : ℝ) - P.eps) * nsq x - (P.Ktot : ℝ) * P.rho * nsq x := by push_cast; ring
  rw [hexp]
  linarith [hsum, hpsd, gg1]

/-! ## The Melissen--Schuur local certificate (generated; kernel-checked) -/

def msLocal : LocalCert where
  Fr := ![((28328988727/200000000000 : ℚ), (736989415317/1000000000000 : ℚ)), ((459782702529/1000000000000 : ℚ), (379492589569/500000000000 : ℚ)), ((818137758893/1000000000000 : ℚ), (763010584683/1000000000000 : ℚ)), ((171671011273/200000000000 : ℚ), (263010584683/1000000000000 : ℚ)), ((540217297471/1000000000000 : ℚ), (120507410431/500000000000 : ℚ)), ((181862241107/1000000000000 : ℚ), (236989415317/1000000000000 : ℚ))]
  wit := ![⟨(0 : ℚ), (1 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(1 : ℚ), (1 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(1 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(0 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(283289887270839/1000000000000000 : ℚ), (1 : ℚ),
      ![(111307868742353/250000000000000 : ℚ), (33068766888577/40000000000000 : ℚ), (138692131257647/250000000000000 : ℚ), (-75758005494187/100000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(-344306977084331/1000000000000000 : ℚ), (2598620091775647/1000000000000000 : ℚ), (344306977084331/1000000000000000 : ℚ), (-2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(2598620091775647/1000000000000000 : ℚ), (-125731696039663/40000000000000 : ℚ), (-2598620091775647/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(344306977084331/1000000000000000 : ℚ), (-2598620091775647/1000000000000000 : ℚ), (-344306977084331/1000000000000000 : ℚ), (2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (2381295629841561/1000000000000000 : ℚ), (125731696039663/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(318137758893189/500000000000000 : ℚ), (1 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (492508232053811/1000000000000000 : ℚ), (672558727948263/1000000000000000 : ℚ), (507491767946189/1000000000000000 : ℚ), (-26453028761093/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-41811984026137/1000000000000000 : ℚ), (1876794302199297/1000000000000000 : ℚ), (41811984026137/1000000000000000 : ℚ), (-115340516912433/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1876794302199297/1000000000000000 : ℚ), (-2790528505852161/1000000000000000 : ℚ), (-1876794302199297/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (41811984026137/1000000000000000 : ℚ), (-1876794302199297/1000000000000000 : ℚ), (-41811984026137/1000000000000000 : ℚ), (115340516912433/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-115340516912433/62500000000000 : ℚ), (0 : ℚ), (115340516912433/62500000000000 : ℚ), (2790528505852161/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(716710112729161/1000000000000000 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (111307868742353/250000000000000 : ℚ), (33068766888577/40000000000000 : ℚ), (138692131257647/250000000000000 : ℚ), (-75758005494187/100000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (344306977084331/1000000000000000 : ℚ), (-2598620091775647/1000000000000000 : ℚ), (-344306977084331/1000000000000000 : ℚ), (2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2598620091775647/1000000000000000 : ℚ), (125731696039663/40000000000000 : ℚ), (2598620091775647/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-344306977084331/1000000000000000 : ℚ), (2598620091775647/1000000000000000 : ℚ), (344306977084331/1000000000000000 : ℚ), (-2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2381295629841561/1000000000000000 : ℚ), (0 : ℚ), (-2381295629841561/1000000000000000 : ℚ), (-125731696039663/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(181862241106811/500000000000000 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (492508232053811/1000000000000000 : ℚ), (672558727948263/1000000000000000 : ℚ), (507491767946189/1000000000000000 : ℚ), (-26453028761093/40000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (41811984026137/1000000000000000 : ℚ), (-1876794302199297/1000000000000000 : ℚ), (-41811984026137/1000000000000000 : ℚ), (115340516912433/62500000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1876794302199297/1000000000000000 : ℚ), (2790528505852161/1000000000000000 : ℚ), (1876794302199297/1000000000000000 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-41811984026137/1000000000000000 : ℚ), (1876794302199297/1000000000000000 : ℚ), (41811984026137/1000000000000000 : ℚ), (-115340516912433/62500000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (115340516912433/62500000000000 : ℚ), (0 : ℚ), (-115340516912433/62500000000000 : ℚ), (-2790528505852161/1000000000000000 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(0 : ℚ), (236989415316951/500000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(28328988727/100000000000 : ℚ), (526021169366197/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-181862241107/500000000000 : ℚ), (473978830633803/1000000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(2 : ℚ), (-28328988727/50000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (28328988727/50000000000 : ℚ)],
      ![(-28328988727/50000000000 : ℚ), (-52042338732393/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (181862241107/250000000000 : ℚ), (52042338732393/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (181862241107/250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (-181862241107/250000000000 : ℚ)],
      ![(28328988727/50000000000 : ℚ), (52042338732393/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-181862241107/250000000000 : ℚ), (-52042338732393/500000000000000 : ℚ)]]⟩,
    ⟨(1 : ℚ), (263010584683049/500000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-181862241107/500000000000 : ℚ), (473978830633803/1000000000000000 : ℚ), (28328988727/100000000000 : ℚ), (526021169366197/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ), (181862241107/250000000000 : ℚ), (0 : ℚ), (-181862241107/250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (181862241107/250000000000 : ℚ), (52042338732393/500000000000000 : ℚ), (-28328988727/50000000000 : ℚ), (-52042338732393/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-28328988727/50000000000 : ℚ), (-2 : ℚ), (28328988727/50000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-181862241107/250000000000 : ℚ), (-52042338732393/500000000000000 : ℚ), (28328988727/50000000000 : ℚ), (52042338732393/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(179177528182189/500000000000000 : ℚ), (7468816190297/15625000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (-27447364773/12500000000000 : ℚ), (-6082906763421/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (102109033753733/200000000000000 : ℚ), (-133060937007229/200000000000000 : ℚ), (19666024816527/40000000000000 : ℚ), (335693795899783/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (19547649230007/100000000000000 : ℚ), (270760345969399/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54364789416037/200000000000000 : ℚ), (354220853629129/1000000000000000 : ℚ), (15269490956023/200000000000000 : ℚ), (104258454432073/1000000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-2174389572763/100000000000000 : ℚ), (820029650607/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (538030653509/31250000000000 : ℚ), (-140791941661899/250000000000000 : ℚ), (2263457407671/500000000000000 : ℚ), (559067618394561/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (820029650607/200000000000000 : ℚ), (1797748239839/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5595992966753/500000000000000 : ℚ), (-1512552398002297/1000000000000000 : ℚ), (-15292134186541/1000000000000000 : ℚ), (755377324881229/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (538030653509/31250000000000 : ℚ), (5595992966753/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-29603643592711/500000000000000 : ℚ), (2630818210148831/1000000000000000 : ℚ), (20995153136567/500000000000000 : ℚ), (-1321005098041169/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-140791941661899/250000000000000 : ℚ), (-1512552398002297/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2630818210148831/1000000000000000 : ℚ), (163699376921751/200000000000000 : ℚ), (-413530088700247/200000000000000 : ℚ), (347027756696771/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (2263457407671/500000000000000 : ℚ), (-15292134186541/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (20995153136567/500000000000000 : ℚ), (-413530088700247/200000000000000 : ℚ), (-11629305272119/250000000000000 : ℚ), (65091955552743/31250000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (559067618394561/1000000000000000 : ℚ), (755377324881229/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1321005098041169/500000000000000 : ℚ), (347027756696771/500000000000000 : ℚ), (65091955552743/31250000000000 : ℚ), (-551202540789/250000000000 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (387142855145433/200000000000000 : ℚ), (-365008902057619/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-987230463856439/1000000000000000 : ℚ), (1574381609124813/1000000000000000 : ℚ), (-474241905935363/500000000000000 : ℚ), (-604686353533597/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-365008902057619/1000000000000000 : ℚ), (-80020778604039/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (32173808176423/62500000000000 : ℚ), (126722114111457/1000000000000000 : ℚ), (-2995440575303/20000000000000 : ℚ), (1665972154831/50000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-987230463856439/1000000000000000 : ℚ), (32173808176423/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (31523084504877/1000000000000000 : ℚ), (-1400697594804023/1000000000000000 : ℚ), (477853689675781/500000000000000 : ℚ), (442958331990627/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1574381609124813/1000000000000000 : ℚ), (126722114111457/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1400697594804023/1000000000000000 : ℚ), (-435783290994177/1000000000000000 : ℚ), (-17368401432079/100000000000000 : ℚ), (1931632355517/6250000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-474241905935363/500000000000000 : ℚ), (-2995440575303/20000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (477853689675781/500000000000000 : ℚ), (-17368401432079/100000000000000 : ℚ), (-1444713496167/200000000000000 : ℚ), (16172802154297/50000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-604686353533597/500000000000000 : ℚ), (1665972154831/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (442958331990627/500000000000000 : ℚ), (1931632355517/6250000000000 : ℚ), (16172802154297/50000000000000 : ℚ), (-17119030998967/50000000000000 : ℚ)]]⟩,
    ⟨(320822471817811/500000000000000 : ℚ), (8156183809703/15625000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (102109033753733/200000000000000 : ℚ), (-133060937007229/200000000000000 : ℚ), (19666024816527/40000000000000 : ℚ), (335693795899783/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-27447364773/12500000000000 : ℚ), (-6082906763421/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-54364789416037/200000000000000 : ℚ), (354220853629129/1000000000000000 : ℚ), (15269490956023/200000000000000 : ℚ), (104258454432073/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (19547649230007/100000000000000 : ℚ), (270760345969399/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (29603643592711/500000000000000 : ℚ), (-2630818210148831/1000000000000000 : ℚ), (-20995153136567/500000000000000 : ℚ), (1321005098041169/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-538030653509/31250000000000 : ℚ), (-5595992966753/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-2630818210148831/1000000000000000 : ℚ), (-163699376921751/200000000000000 : ℚ), (413530088700247/200000000000000 : ℚ), (-347027756696771/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (140791941661899/250000000000000 : ℚ), (1512552398002297/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-20995153136567/500000000000000 : ℚ), (413530088700247/200000000000000 : ℚ), (11629305272119/250000000000000 : ℚ), (-65091955552743/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-2263457407671/500000000000000 : ℚ), (15292134186541/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1321005098041169/500000000000000 : ℚ), (-347027756696771/500000000000000 : ℚ), (-65091955552743/31250000000000 : ℚ), (551202540789/250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-559067618394561/1000000000000000 : ℚ), (-755377324881229/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-538030653509/31250000000000 : ℚ), (140791941661899/250000000000000 : ℚ), (-2263457407671/500000000000000 : ℚ), (-559067618394561/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (2174389572763/100000000000000 : ℚ), (-820029650607/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-5595992966753/500000000000000 : ℚ), (1512552398002297/1000000000000000 : ℚ), (15292134186541/1000000000000000 : ℚ), (-755377324881229/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-820029650607/200000000000000 : ℚ), (-1797748239839/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-31523084504877/1000000000000000 : ℚ), (1400697594804023/1000000000000000 : ℚ), (-477853689675781/500000000000000 : ℚ), (-442958331990627/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (987230463856439/1000000000000000 : ℚ), (-32173808176423/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1400697594804023/1000000000000000 : ℚ), (435783290994177/1000000000000000 : ℚ), (17368401432079/100000000000000 : ℚ), (-1931632355517/6250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-1574381609124813/1000000000000000 : ℚ), (-126722114111457/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-477853689675781/500000000000000 : ℚ), (17368401432079/100000000000000 : ℚ), (1444713496167/200000000000000 : ℚ), (-16172802154297/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (474241905935363/500000000000000 : ℚ), (2995440575303/20000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-442958331990627/500000000000000 : ℚ), (-1931632355517/6250000000000 : ℚ), (-16172802154297/50000000000000 : ℚ), (17119030998967/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (604686353533597/500000000000000 : ℚ), (-1665972154831/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (987230463856439/1000000000000000 : ℚ), (-1574381609124813/1000000000000000 : ℚ), (474241905935363/500000000000000 : ℚ), (604686353533597/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-387142855145433/200000000000000 : ℚ), (365008902057619/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-32173808176423/62500000000000 : ℚ), (-126722114111457/1000000000000000 : ℚ), (2995440575303/20000000000000 : ℚ), (-1665972154831/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (365008902057619/1000000000000000 : ℚ), (80020778604039/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩]
  own := ![0, 2, 3, 5, 0, 1, 3, 4, 0, 2, 1, 1]
  mu := ![(0 : ℚ), (14289099093/250000000000 : ℚ), (0 : ℚ), (14289099093/250000000000 : ℚ), (21764887041/250000000000 : ℚ), (111548424719/1000000000000 : ℚ), (21764887041/250000000000 : ℚ), (111548424719/1000000000000 : ℚ), (12737356081/125000000000 : ℚ), (101898848647/1000000000000 : ℚ), (142336782097/1000000000000 : ℚ), (71168391049/500000000000 : ℚ)]
  rho := (1/500 : ℚ)
  alpha := ![![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(136854972949/100000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1286022652197/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(237047061847/200000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1172525337241/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(136854972949/100000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1286022652197/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(831172562111/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(772948769707/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(237047061847/200000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1172525337241/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (813548107349/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (875182952551/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (875182952551/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (813548107349/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (81822570563/62500000000 : ℚ)]], ![![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)], ![(77462922193/50000000000 : ℚ), (170380780439/250000000000 : ℚ)], ![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)], ![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)], ![(1172484460439/1000000000000 : ℚ), (57250595047/62500000000 : ℚ)], ![(148561272433/125000000000 : ℚ), (1157150915181/1000000000000 : ℚ)]], ![![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)], ![(1172484460439/1000000000000 : ℚ), (57250595047/62500000000 : ℚ)], ![(148561272433/125000000000 : ℚ), (1157150915181/1000000000000 : ℚ)], ![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)], ![(77462922193/50000000000 : ℚ), (170380780439/250000000000 : ℚ)], ![(773920239351/500000000000 : ℚ), (310997904873/250000000000 : ℚ)]]]
  s := ![![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(8340532584542869/1000000000000000 : ℚ), (0 : ℚ)], ![(1308823422050151/200000000000000 : ℚ), (0 : ℚ)], ![(8340532584542869/1000000000000000 : ℚ), (0 : ℚ)], ![(1308823422050151/200000000000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (431862241107/125000000000 : ℚ)], ![(0 : ℚ), (431862241107/125000000000 : ℚ)], ![(387745628739067/40000000000000 : ℚ), (1755047942425989/250000000000000 : ℚ)], ![(387745628739067/40000000000000 : ℚ), (1755047942425989/250000000000000 : ℚ)]]
  kap := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6932421837664777142444636459/500000000000000000000000000 : ℚ), (1011653453837369831103575757/100000000000000000000000000 : ℚ), (6932421837664777142444636459/500000000000000000000000000 : ℚ), (1011653453837369831103575757/100000000000000000000000000 : ℚ), (35336078696472826733241/7812500000000000000000 : ℚ), (35336078696472826733241/7812500000000000000000 : ℚ), (11868634609395284787030193101/500000000000000000000000000 : ℚ), (11868634609395284787030193101/500000000000000000000000000 : ℚ)]
  beta := ![![(1/1000000000000 : ℚ), (1197875010397/1000000000000 : ℚ), (361054285827/200000000000 : ℚ), (2340226193163/1000000000000 : ℚ), (244582691583/125000000000 : ℚ), (1678686253941/1000000000000 : ℚ)], ![(1892285209113/1000000000000 : ℚ), (662692032603/500000000000 : ℚ), (1/1000000000000 : ℚ), (403873292649/250000000000 : ℚ), (1872641442893/1000000000000 : ℚ), (2315834538631/1000000000000 : ℚ)], ![(2340226193163/1000000000000 : ℚ), (244582691583/125000000000 : ℚ), (1678686253941/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1197875010397/1000000000000 : ℚ), (361054285827/200000000000 : ℚ)], ![(403873292649/250000000000 : ℚ), (1872641442893/1000000000000 : ℚ), (2315834538631/1000000000000 : ℚ), (1892285209113/1000000000000 : ℚ), (662692032603/500000000000 : ℚ), (1/1000000000000 : ℚ)], ![(1/1000000000000 : ℚ), (1/500000000000 : ℚ), (370718989393/200000000000 : ℚ), (2422249402717/1000000000000 : ℚ), (1775207735833/1000000000000 : ℚ), (1627268610501/1000000000000 : ℚ)], ![(837962712381/500000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (335616058693/200000000000 : ℚ), (401078354823/250000000000 : ℚ), (66252304443/31250000000 : ℚ)], ![(2422249402717/1000000000000 : ℚ), (1775207735833/1000000000000 : ℚ), (1627268610501/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (370718989393/200000000000 : ℚ)], ![(335616058693/200000000000 : ℚ), (401078354823/250000000000 : ℚ), (66252304443/31250000000 : ℚ), (837962712381/500000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ)], ![(1/1000000000000 : ℚ), (312275289307/250000000000 : ℚ), (28843230007/15625000000 : ℚ), (1856570981339/1000000000000 : ℚ), (1317451342227/1000000000000 : ℚ), (1/500000000000 : ℚ)], ![(1856570981339/1000000000000 : ℚ), (1317451342227/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (312275289307/250000000000 : ℚ), (28843230007/15625000000 : ℚ)], ![(1157043415853/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1497120336341/1000000000000 : ℚ), (1645285572703/1000000000000 : ℚ), (1/500000000000 : ℚ), (1/500000000000 : ℚ)], ![(1645285572703/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (1157043415853/1000000000000 : ℚ), (1/500000000000 : ℚ), (1497120336341/1000000000000 : ℚ)]]
  nu := ![![(0 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ)], ![(4 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ)], ![(4 : ℚ), (4 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ), (4 : ℚ)], ![(4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (0 : ℚ)], ![(0 : ℚ), (274586537611/50000000000000000000000000 : ℚ), (5432084569027334049782485339/250000000000000000000000000 : ℚ), (1139114136751036096920596543/50000000000000000000000000 : ℚ), (1805635728299442557599937869/125000000000000000000000000 : ℚ), (97879506378979380827232637/7812500000000000000000000 : ℚ)], ![(896550067695088466474962119/50000000000000000000000000 : ℚ), (0 : ℚ), (137128686673/25000000000000000000000000 : ℚ), (1519848370650366539365680449/125000000000000000000000000 : ℚ), (2839694649922345148032000473/250000000000000000000000000 : ℚ), (855051295830164762453735847/50000000000000000000000000 : ℚ)], ![(1139114136751036096920596543/50000000000000000000000000 : ℚ), (1805635728299442557599937869/125000000000000000000000000 : ℚ), (97879506378979380827232637/7812500000000000000000000 : ℚ), (0 : ℚ), (274586537611/50000000000000000000000000 : ℚ), (5432084569027334049782485339/250000000000000000000000000 : ℚ)], ![(1519848370650366539365680449/125000000000000000000000000 : ℚ), (2839694649922345148032000473/250000000000000000000000000 : ℚ), (855051295830164762453735847/50000000000000000000000000 : ℚ), (896550067695088466474962119/50000000000000000000000000 : ℚ), (0 : ℚ), (137128686673/25000000000000000000000000 : ℚ)], ![(0 : ℚ), (274684160478115823409591/31250000000000000000000 : ℚ), (137919229989447358253393/15625000000000000000000 : ℚ), (1085840668169919079998263581/125000000000000000000000000 : ℚ), (434565209466257671389336163/50000000000000000000000000 : ℚ), (1/250000000000000 : ℚ)], ![(1085840668169919329998263581/125000000000000000000000000 : ℚ), (434565209466257771389336163/50000000000000000000000000 : ℚ), (0 : ℚ), (1/250000000000000 : ℚ), (274684160478115823409591/31250000000000000000000 : ℚ), (137919229989447358253393/15625000000000000000000 : ℚ)], ![(6474432367683928066227260853/250000000000000000000000000 : ℚ), (0 : ℚ), (13464200347898527186580159797/500000000000000000000000000 : ℚ), (12848824186620087381508590059/500000000000000000000000000 : ℚ), (1911260034673/250000000000000000000000000 : ℚ), (2716630847503/250000000000000000000000000 : ℚ)], ![(12848824186620088403603517227/500000000000000000000000000 : ℚ), (0 : ℚ), (2207736557797/250000000000000000000000000 : ℚ), (3237216183841963998246482863/125000000000000000000000000 : ℚ), (1911260034673/250000000000000000000000000 : ℚ), (2692840069579705688326940877/100000000000000000000000000 : ℚ)]]
  Del := ![(1/500000000000000 : ℚ), (1/500000000000000 : ℚ), (1/500000000000000 : ℚ), (1/500000000000000 : ℚ), (52784312250687611/12500000000000000000000000000000 : ℚ), (26775298167336673/6250000000000000000000000000000 : ℚ), (52784312250687611/12500000000000000000000000000000 : ℚ), (26775298167336673/6250000000000000000000000000000 : ℚ), (14556421/3906250000000000000000 : ℚ), (2086713/488281250000000000000 : ℚ), (228571599493534673/62500000000000000000000000000000 : ℚ), (271432223026534673/62500000000000000000000000000000 : ℚ)]
  aw := ![![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(265585489967/200000000000 : ℚ), (0 : ℚ)], ![(1178897452013/1000000000000 : ℚ), (0 : ℚ)], ![(265585489967/200000000000 : ℚ), (0 : ℚ)], ![(1178897452013/1000000000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (26403991429/31250000000 : ℚ)], ![(0 : ℚ), (26403991429/31250000000 : ℚ)], ![(118144409411/100000000000 : ℚ), (739942666269/1000000000000 : ℚ)], ![(118144409411/100000000000 : ℚ), (739942666269/1000000000000 : ℚ)]]
  L := ![![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-154951158083/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-547502941409/1000000000000 : ℚ), (11594758289/250000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(87709841433/500000000000 : ℚ), (-282117486019/500000000000 : ℚ), (-36499614107/100000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-143201878087/500000000000 : ℚ), (-2943222923/40000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (102406864937/250000000000 : ℚ), (-3766526547/7812500000 : ℚ), (82858826429/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-75261100031/1000000000000 : ℚ), (-342128703/100000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1382599181/100000000000 : ℚ), (-8630726667/62500000000 : ℚ), (-8187333777/50000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-173548604999/250000000000 : ℚ), (17586739809/250000000000 : ℚ), (-376374135193/1000000000000 : ℚ), (-3563734797/100000000000 : ℚ), (-656638182747/1000000000000 : ℚ), (20935636497/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (3061904437/7812500000 : ℚ), (2900835919/125000000000 : ℚ), (20803623157/200000000000 : ℚ), (-260549263757/1000000000000 : ℚ), (201821184949/1000000000000 : ℚ), (-327665468957/500000000000 : ℚ), (-105801045309/500000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-31868031327/125000000000 : ℚ), (-7513296611/200000000000 : ℚ), (-301282122877/1000000000000 : ℚ), (-26551417663/500000000000 : ℚ), (-19970385209/250000000000 : ℚ), (6478302287/125000000000 : ℚ), (-19953527287/1000000000000 : ℚ), (11390860297/1000000000000 : ℚ), (-352193667359/200000000000 : ℚ), (991530111/250000000000 : ℚ), (1 : ℚ), (0 : ℚ)],
      ![(-36477871843/1000000000000 : ℚ), (-54756873651/200000000000 : ℚ), (-110048550727/250000000000 : ℚ), (-273788914503/1000000000000 : ℚ), (-352196653/2500000000 : ℚ), (-21144886901/500000000000 : ℚ), (-37282818547/1000000000000 : ℚ), (-17554961491/1000000000000 : ℚ), (28991081929/125000000000 : ℚ), (-52119014769/100000000000 : ℚ), (-6746225347/200000000000 : ℚ), (1 : ℚ)]]
  D := ![(5147989749/125000000000 : ℚ), (18930579001/200000000000 : ℚ), (118575875023/1000000000000 : ℚ), (11676518867/50000000000 : ℚ), (34877257659/250000000000 : ℚ), (92409214031/500000000000 : ℚ), (20195771487/500000000000 : ℚ), (91007671949/1000000000000 : ℚ), (17686889323/500000000000 : ℚ), (51504937989/250000000000 : ℚ), (25155469297/1000000000000 : ℚ), (75621745933/500000000000 : ℚ)]
  lam := (473/12500 : ℚ)
  eps := (17/1000000000000 : ℚ)
  betaG := (1/500000000000 : ℚ)

set_option maxHeartbeats 0 in
theorem msLocal_ok : msLocal.check = true := by decide +kernel


theorem msLocal_consts :
    ((29872706223690 : ℚ) / 10 ^ 14) ^ 2 ≤ msLocal.Ctot - msLocal.Dtot - msLocal.betaG * msLocal.rho ∧
    (1 : ℚ) / 80 ≤ msLocal.lam - msLocal.eps - msLocal.Ktot * msLocal.rho := by
  constructor <;> decide +kernel

/-- KERNEL-CHECKED LOCAL OPTIMALITY OF THE MELISSEN--SCHUUR CONFIGURATION.
    Let x ∈ ℝ¹² be the displacement of the six centers from the rational
    Melissen--Schuur reference (12 decimals), with Euclidean norm at most
    1/500.  If the displaced configuration covers the closed unit square with
    radius r, then r² ≥ 0.29872706223690² + |x|²/80.  (R_MS = 0.29872706223692…) -/
theorem ms_local_optimality (x : V) (hx : nsq x ≤ ((1 : ℝ) / 500) ^ 2) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (cfg msLocal.Fr x m) ≤ r ^ 2) :
    (((29872706223690 : ℚ) / 10 ^ 14 : ℚ) : ℝ) ^ 2 + nsq x / 80 ≤ r ^ 2 := by
  have hrho : (msLocal.rho : ℝ) = 1 / 500 := by
    simp only [msLocal]
    norm_num
  have h := LocalCert.sound msLocal msLocal_ok x (by rw [hrho]; exact hx) r hcov
  obtain ⟨c1, c2⟩ := msLocal_consts
  have c1' : ((((29872706223690 : ℚ) / 10 ^ 14) ^ 2 : ℚ) : ℝ) ≤
      ((msLocal.Ctot - msLocal.Dtot - msLocal.betaG * msLocal.rho : ℚ) : ℝ) := by exact_mod_cast c1
  have c2' : (((1 : ℚ) / 80 : ℚ) : ℝ) ≤ ((msLocal.lam - msLocal.eps - msLocal.Ktot * msLocal.rho : ℚ) : ℝ) := by
    exact_mod_cast c2
  push_cast at c1' c2' h
  have hn := nsq_nonneg x
  have hmul : (1 / 80 : ℝ) * nsq x ≤ ((msLocal.lam : ℝ) - msLocal.eps - msLocal.Ktot * msLocal.rho) * nsq x :=
    mul_le_mul_of_nonneg_right c2' hn
  push_cast
  nlinarith [h, c1', hmul]

/-! ## Localization corollary at Rt2 = 0.298727065

`P6R.area_cover_Rt2` exhibits a covering of radius Rt2 = 0.298727065.  Any
covering of radius at most Rt2 whose configuration lies within Euclidean
distance 1/500 of the Melissen--Schuur reference is within 1/2700 of the
reference in every coordinate. -/

theorem ms_local_loc (x : V) (hx : nsq x ≤ ((1 : ℝ) / 500) ^ 2) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ (298727065 : ℝ) / 10 ^ 9)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (cfg msLocal.Fr x m) ≤ r ^ 2) :
    ∀ j : Fin 12, |x j| ≤ 1 / 2700 := by
  have h := ms_local_optimality x hx r hcov
  have hr2 : r ^ 2 ≤ ((298727065 : ℝ) / 10 ^ 9) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  push_cast at h
  have hc : ((298727065 : ℝ) / 10 ^ 9) ^ 2 * 80 - ((29872706223690 : ℝ) / 10 ^ 14) ^ 2 * 80 ≤
      (1 / 2700) ^ 2 := by norm_num
  have hn : nsq x ≤ (1 / 2700 : ℝ) ^ 2 := by linarith
  intro j
  exact abs_le_of_sq_le_sq (le_trans (sq_le_nsq x j) hn) (by norm_num)

/-! ## Exclusion form of a local certificate

If the certified constant, minus the worst case of a possibly negative
quadratic coefficient over the ball, exceeds T, then no covering by a
configuration in the ball has squared radius at most T. -/

theorem LocalCert.excl (P : LocalCert) (hP : P.check = true) (T : ℚ)
    (hT : T < P.Ctot - P.Dtot - P.betaG * P.rho +
      min 0 (P.lam - P.eps - P.Ktot * P.rho) * P.rho ^ 2)
    (x : V) (hx : nsq x ≤ (P.rho : ℝ) ^ 2) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (cfg P.Fr x m) ≤ r ^ 2) :
    (T : ℝ) < r ^ 2 := by
  have h := LocalCert.sound P hP x hx r hcov
  have hT' := (Rat.cast_lt (K := ℝ)).mpr hT
  push_cast at h hT'
  have hn := nsq_nonneg x
  have hmin : min (0 : ℝ) ((P.lam : ℝ) - P.eps - P.Ktot * P.rho) * (P.rho : ℝ) ^ 2 ≤
      ((P.lam : ℝ) - P.eps - P.Ktot * P.rho) * nsq x := by
    rcases le_total 0 ((P.lam : ℝ) - P.eps - P.Ktot * P.rho) with h0 | h0
    · rw [min_eq_left h0, zero_mul]
      exact mul_nonneg h0 hn
    · rw [min_eq_right h0]
      exact mul_le_mul_of_nonpos_left hx h0
  linarith

/-! ## The competitor exclusion certificate (generated; kernel-checked) -/

def compLocal : LocalCert where
  Fr := ![((47807521719/200000000000 : ℚ), (410232256221/500000000000 : ℚ)), ((239037609971/1000000000000 : ℚ), (44883872349/250000000000 : ℚ)), ((739037610003/1000000000000 : ℚ), (106769444447/125000000000 : ℚ)), ((263649354189/1000000000000 : ℚ), (1/2 : ℚ)), ((739037610001/1000000000000 : ℚ), (7292222221/50000000000 : ℚ)), ((157114826837/200000000000 : ℚ), (499999999997/1000000000000 : ℚ))]
  wit := ![⟨(0 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(1 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(0 : ℚ), (1 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(1 : ℚ), (1 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(478075220006527/1000000000000000 : ℚ), (1 : ℚ),
      ![(478075221476793/1000000000000000 : ℚ), (44883871763107/125000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (521924778523207/1000000000000000 : ℚ), (-72922222006651/250000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(-43849556922933/500000000000000 : ℚ), (28725677847497/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (43849556922933/500000000000000 : ℚ), (-36461110900651/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(28725677847497/40000000000000 : ℚ), (-3906249989/1953125000 : ℚ), (0 : ℚ), (0 : ℚ), (-28725677847497/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(43849556922933/500000000000000 : ℚ), (-28725677847497/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-43849556922933/500000000000000 : ℚ), (36461110900651/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-36461110900651/62500000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (36461110900651/62500000000000 : ℚ), (3906249989/1953125000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(0 : ℚ), (640929021133933/1000000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(372954881608401/500000000000000 : ℚ), (17507349130873/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-82270998489019/100000000000000 : ℚ), (13742650869127/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(390058790121491/125000000000000 : ℚ), (-2327589278241227/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2327589278241227/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-2327589278241227/1000000000000000 : ℚ), (-11747629193193/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1283621045308551/500000000000000 : ℚ), (11747629193193/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (1283621045308551/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-390058790121491/125000000000000 : ℚ), (-1283621045308551/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(2327589278241227/1000000000000000 : ℚ), (11747629193193/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1283621045308551/500000000000000 : ℚ), (-11747629193193/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(0 : ℚ), (359070978869407/1000000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-372954885894339/500000000000000 : ℚ), (280117584838061/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (822709989608781/1000000000000000 : ℚ), (219882415161939/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-3120470338869149/1000000000000000 : ℚ), (-1163794659169613/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1163794659169613/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-1163794659169613/500000000000000 : ℚ), (11747628770693/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (641810530016387/250000000000000 : ℚ), (-11747628770693/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (641810530016387/250000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (3120470338869149/1000000000000000 : ℚ), (-641810530016387/250000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1163794659169613/500000000000000 : ℚ), (-11747628770693/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-641810530016387/250000000000000 : ℚ), (11747628770693/31250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(19123008800087/40000000000000 : ℚ), (0 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (95615044006733/200000000000000 : ℚ), (-44883872346307/125000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (104384955993267/200000000000000 : ℚ), (291688888822499/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-21924779965019/250000000000000 : ℚ), (-718141957497823/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (21924779965019/250000000000000 : ℚ), (116675555521999/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-718141957497823/1000000000000000 : ℚ), (-49999999997/25000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (718141957497823/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (21924779965019/250000000000000 : ℚ), (718141957497823/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-21924779965019/250000000000000 : ℚ), (-116675555521999/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (116675555521999/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-116675555521999/200000000000000 : ℚ), (49999999997/25000000000 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]]⟩,
    ⟨(1 : ℚ), (708311111153621/1000000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-147371620117809/200000000000000 : ℚ), (411808997839781/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (121091346690547/200000000000000 : ℚ), (588191002160219/1000000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (112944719826871/40000000000000 : ℚ), (2080605793079751/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2080605793079751/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2080605793079751/1000000000000000 : ℚ), (62254425188981/125000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1709578528177793/1000000000000000 : ℚ), (-62254425188981/125000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1709578528177793/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-112944719826871/40000000000000 : ℚ), (1709578528177793/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2080605793079751/1000000000000000 : ℚ), (-62254425188981/125000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1709578528177793/1000000000000000 : ℚ), (62254425188981/125000000000000 : ℚ)]]⟩,
    ⟨(1 : ℚ), (291688888839729/1000000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (368429050299427/500000000000000 : ℚ), (411808997834623/1000000000000000 : ℚ), (-302728366728077/500000000000000 : ℚ), (588191002165377/1000000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2823617995687721/1000000000000000 : ℚ), (520151448279799/250000000000000 : ℚ), (0 : ℚ), (-520151448279799/250000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (520151448279799/250000000000000 : ℚ), (-99607080308757/200000000000000 : ℚ), (-854789264098551/500000000000000 : ℚ), (99607080308757/200000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-854789264098551/500000000000000 : ℚ), (2823617995687721/1000000000000000 : ℚ), (854789264098551/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-520151448279799/250000000000000 : ℚ), (99607080308757/200000000000000 : ℚ), (854789264098551/500000000000000 : ℚ), (-99607080308757/200000000000000 : ℚ)]]⟩,
    ⟨(262305872093919/500000000000000 : ℚ), (645844444419357/1000000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (87/25000000000000 : ℚ), (3381/1000000000000000 : ℚ), (7812500000031/15625000000000 : ℚ), (139717876990421/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (62499999999317/125000000000000 : ℚ), (-279435753984223/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (605456733453649/1000000000000000 : ℚ), (147047750540181/250000000000000 : ℚ), (2053146361513/31250000000000 : ℚ), (4589780012481/125000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-134231483404413/200000000000000 : ℚ), (93772689434857/250000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1623/100000000000000 : ℚ), (-9827/1000000000000000 : ℚ), (-1447/1000000000000000 : ℚ), (1160045961903513/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-14783/1000000000000000 : ℚ), (-1160045961893687/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-9827/1000000000000000 : ℚ), (-2863/1000000000000000 : ℚ), (5411/1000000000000000 : ℚ), (225393016275397/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (883/200000000000000 : ℚ), (-563482540687061/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1447/1000000000000000 : ℚ), (5411/1000000000000000 : ℚ), (3801/500000000000000 : ℚ), (330638102249297/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-1231/200000000000000 : ℚ), (-330638102252003/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1160045961903513/1000000000000000 : ℚ), (225393016275397/200000000000000 : ℚ), (330638102249297/500000000000000 : ℚ), (-1775281717430823/1000000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-455330541600527/250000000000000 : ℚ), (324158318026919/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-14783/1000000000000000 : ℚ), (883/200000000000000 : ℚ), (-1231/200000000000000 : ℚ), (-455330541600527/250000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (10469/500000000000000 : ℚ), (1821322166397693/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1160045961893687/1000000000000000 : ℚ), (-563482540687061/500000000000000 : ℚ), (-330638102252003/500000000000000 : ℚ), (324158318026919/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (1821322166397693/1000000000000000 : ℚ), (119662111330071/250000000000000 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (564723599130851/200000000000000 : ℚ), (-1709578528191211/1000000000000000 : ℚ), (-1411808997841679/1000000000000000 : ℚ), (-31829409911967/50000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-56472359912503/40000000000000 : ℚ), (2346166726430551/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1709578528191211/1000000000000000 : ℚ), (-7781803148673/15625000000000 : ℚ), (-46378408112751/250000000000000 : ℚ), (4440646889249/100000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (379018432128443/200000000000000 : ℚ), (226814466311291/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1411808997841679/1000000000000000 : ℚ), (-46378408112751/250000000000000 : ℚ), (999/1000000000000000 : ℚ), (3475703893033/40000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (35295224946017/25000000000000 : ℚ), (98621035125179/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-31829409911967/50000000000000 : ℚ), (4440646889249/100000000000000 : ℚ), (3475703893033/40000000000000 : ℚ), (-116637222361253/500000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (109939120182703/200000000000000 : ℚ), (368882765293/1953125000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-56472359912503/40000000000000 : ℚ), (379018432128443/200000000000000 : ℚ), (35295224946017/25000000000000 : ℚ), (109939120182703/200000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-5621/200000000000000 : ℚ), (-244478776155573/100000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2346166726430551/1000000000000000 : ℚ), (226814466311291/500000000000000 : ℚ), (98621035125179/1000000000000000 : ℚ), (368882765293/1953125000000 : ℚ), (0 : ℚ), (0 : ℚ), (-244478776155573/100000000000000 : ℚ), (-321248454226299/500000000000000 : ℚ)]]⟩,
    ⟨(262305872093081/500000000000000 : ℚ), (1416622222309/4000000000000 : ℚ),
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (7812499999969/15625000000000 : ℚ), (-6985893849673/25000000000000 : ℚ), (-87/25000000000000 : ℚ), (3381/1000000000000000 : ℚ), (62500000000683/125000000000000 : ℚ), (279435753983539/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-65700683571089/1000000000000000 : ℚ), (1147445003201/31250000000000 : ℚ), (-605456733455241/1000000000000000 : ℚ), (588191002164873/1000000000000000 : ℚ), (67115741702633/100000000000000 : ℚ), (75018151546539/200000000000000 : ℚ)],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3801/500000000000000 : ℚ), (-330638102257181/500000000000000 : ℚ), (1447/1000000000000000 : ℚ), (5411/1000000000000000 : ℚ), (1231/200000000000000 : ℚ), (661276204508951/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-330638102257181/500000000000000 : ℚ), (-1775281717418239/1000000000000000 : ℚ), (-1160045961913881/1000000000000000 : ℚ), (1126965081384423/1000000000000000 : ℚ), (1821322166428243/1000000000000000 : ℚ), (81039579504227/125000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1447/1000000000000000 : ℚ), (-1160045961913881/1000000000000000 : ℚ), (-1623/100000000000000 : ℚ), (-9827/1000000000000000 : ℚ), (14783/1000000000000000 : ℚ), (1160045961923707/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5411/1000000000000000 : ℚ), (1126965081384423/1000000000000000 : ℚ), (-9827/1000000000000000 : ℚ), (2863/1000000000000000 : ℚ), (883/200000000000000 : ℚ), (-563482540693643/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1231/200000000000000 : ℚ), (1821322166428243/1000000000000000 : ℚ), (14783/1000000000000000 : ℚ), (883/200000000000000 : ℚ), (-10469/500000000000000 : ℚ), (-910661083216329/500000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (661276204508951/1000000000000000 : ℚ), (81039579504227/125000000000000 : ℚ), (1160045961923707/1000000000000000 : ℚ), (-563482540693643/500000000000000 : ℚ), (-910661083216329/500000000000000 : ℚ), (47864844535347/100000000000000 : ℚ)]],
      ![![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (999/1000000000000000 : ℚ), (43446298666061/500000000000000 : ℚ), (1411808997838069/1000000000000000 : ℚ), (-92756816230511/500000000000000 : ℚ), (-352952249459767/250000000000000 : ℚ), (986210351289/10000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (43446298666061/500000000000000 : ℚ), (58318611183049/250000000000000 : ℚ), (-636588198252183/1000000000000000 : ℚ), (-22203234446393/500000000000000 : ℚ), (549695600920061/1000000000000000 : ℚ), (-18886797583941/100000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1411808997838069/1000000000000000 : ℚ), (-636588198252183/1000000000000000 : ℚ), (-2823617995705241/1000000000000000 : ℚ), (-427394632045921/250000000000000 : ℚ), (1411808997867173/1000000000000000 : ℚ), (2346166726435867/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-92756816230511/500000000000000 : ℚ), (-22203234446393/500000000000000 : ℚ), (-427394632045921/250000000000000 : ℚ), (498035401540561/1000000000000000 : ℚ), (947546080322353/500000000000000 : ℚ), (-18145157305911/40000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-352952249459767/250000000000000 : ℚ), (549695600920061/1000000000000000 : ℚ), (1411808997867173/1000000000000000 : ℚ), (947546080322353/500000000000000 : ℚ), (-5621/200000000000000 : ℚ), (-2444787761564767/1000000000000000 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (986210351289/10000000000000 : ℚ), (-18886797583941/100000000000000 : ℚ), (2346166726435867/1000000000000000 : ℚ), (-18145157305911/40000000000000 : ℚ), (-2444787761564767/1000000000000000 : ℚ), (128499381697437/200000000000000 : ℚ)]]⟩]
  own := ![1, 4, 0, 2, 0, 0, 1, 1, 2, 4, 2, 3]
  mu := ![(56721977/500000000000 : ℚ), (13814203717/200000000000 : ℚ), (14180603/125000000000 : ℚ), (345355093/5000000000 : ℚ), (52152101057/500000000000 : ℚ), (61438721689/500000000000 : ℚ), (122877443959/1000000000000 : ℚ), (20860840487/200000000000 : ℚ), (6740289417/125000000000 : ℚ), (10784463069/200000000000 : ℚ), (18713946969/125000000000 : ℚ), (74855787859/500000000000 : ℚ)]
  rho := (1/70 : ℚ)
  alpha := ![![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(871105803401/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(654785415933/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(51201433033/62500000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(654785415933/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(654785415933/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(654785415933/500000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1272799788523/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721216057/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721216057/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1364170073861/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721216057/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721216057/500000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (827721219069/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1272799798333/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721219069/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (136417007933/100000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721219069/500000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (827721219069/500000000000 : ℚ)]], ![![(1309570833371/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(21777645183/25000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1309570833371/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1309570833371/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(204805732293/250000000000 : ℚ), (1000000000001/1000000000000 : ℚ)], ![(1309570833371/1000000000000 : ℚ), (1000000000001/1000000000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1557271017587/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017587/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1265493985183/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017587/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017587/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (69841086859/62500000000 : ℚ)]], ![![(1000000000001/1000000000000 : ℚ), (1557271017593/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017593/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017593/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1557271017593/1000000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (253098797039/200000000000 : ℚ)], ![(1000000000001/1000000000000 : ℚ), (1117457389749/1000000000000 : ℚ)]], ![![(643461086859/500000000000 : ℚ), (1519656762251/1000000000000 : ℚ)], ![(643461086859/500000000000 : ℚ), (1519656762251/1000000000000 : ℚ)], ![(321730543429/250000000000 : ℚ), (106441282909/100000000000 : ℚ)], ![(162008478939/200000000000 : ℚ), (1495299366299/1000000000000 : ℚ)], ![(643461086859/500000000000 : ℚ), (1519656762251/1000000000000 : ℚ)], ![(50627649669/62500000000 : ℚ), (19510458681/15625000000 : ℚ)]], ![![(643461086861/500000000000 : ℚ), (1519656762253/1000000000000 : ℚ)], ![(643461086861/500000000000 : ℚ), (1519656762253/1000000000000 : ℚ)], ![(643461086861/500000000000 : ℚ), (1519656762253/1000000000000 : ℚ)], ![(405021197353/500000000000 : ℚ), (14952993663/10000000000 : ℚ)], ![(51476886949/40000000000 : ℚ), (106441282909/100000000000 : ℚ)], ![(101255299337/125000000000 : ℚ), (1248669355593/1000000000000 : ℚ)]]]
  s := ![![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(68725677734857/20000000000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (2063738625551533/250000000000000 : ℚ)], ![(0 : ℚ), (1650990915800049/200000000000000 : ℚ)], ![(1718141957437823/500000000000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (6984829581831277/1000000000000000 : ℚ)], ![(0 : ℚ), (6984829581926113/1000000000000000 : ℚ)], ![(7193207767665861/1000000000000000 : ℚ), (10339569444169611/1000000000000000 : ℚ)], ![(1798301941923241/250000000000000 : ℚ), (10339569444282217/1000000000000000 : ℚ)]]
  kap := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (45000571480895658037276581/10000000000000000000000000 : ℚ), (1708200244765316667080565381/125000000000000000000000000 : ℚ), (1366560213497861291729934381/100000000000000000000000000 : ℚ), (2250028595051531078025991333/500000000000000000000000000 : ℚ), (10877272670570172420733668599/1000000000000000000000000000 : ℚ), (10877272670759766752449106009/1000000000000000000000000000 : ℚ), (24969695200965914914766195559/1000000000000000000000000000 : ℚ), (24969695201221368805769846909/1000000000000000000000000000 : ℚ)]
  beta := ![![(36214316847/20000000000 : ℚ), (1/1000000000000 : ℚ), (2336775789891/1000000000000 : ℚ), (19982486299/15625000000 : ℚ), (1620887611031/1000000000000 : ℚ), (489003755413/250000000000 : ℚ)], ![(463309442731/200000000000 : ℚ), (1674119137881/1000000000000 : ℚ), (1883672002317/1000000000000 : ℚ), (375570870979/200000000000 : ℚ), (1/1000000000000 : ℚ), (1241531993773/1000000000000 : ℚ)], ![(1/1000000000000 : ℚ), (181071583829/100000000000 : ℚ), (162088760941/100000000000 : ℚ), (319719780269/250000000000 : ℚ), (2336775788767/1000000000000 : ℚ), (1956015020311/1000000000000 : ℚ)], ![(837059569797/500000000000 : ℚ), (2316547209243/1000000000000 : ℚ), (1/1000000000000 : ℚ), (375570870979/200000000000 : ℚ), (75346880093/40000000000 : ℚ), (1241531993783/1000000000000 : ℚ)], ![(1/1000000000000 : ℚ), (452678959817/250000000000 : ℚ), (1/500000000000 : ℚ), (245596452767/200000000000 : ℚ), (941836001161/500000000000 : ℚ), (268957151259/200000000000 : ℚ)], ![(1/1000000000000 : ℚ), (1693378660367/1000000000000 : ℚ), (1675447893929/1000000000000 : ℚ), (1/500000000000 : ℚ), (91091017649/40000000000 : ℚ), (852267376041/500000000000 : ℚ)], ![(105836166803/62500000000 : ℚ), (1/1000000000000 : ℚ), (569318861101/250000000000 : ℚ), (1/500000000000 : ℚ), (104715493473/62500000000 : ℚ), (852267376037/500000000000 : ℚ)], ![(181071584441/100000000000 : ℚ), (1/1000000000000 : ℚ), (1883672002319/1000000000000 : ℚ), (1227982264519/1000000000000 : ℚ), (1/500000000000 : ℚ), (336196439093/250000000000 : ℚ)], ![(1631720192173/1000000000000 : ℚ), (1120773303853/500000000000 : ℚ), (1/1000000000000 : ℚ), (1643140606981/1000000000000 : ℚ), (1823545968697/1000000000000 : ℚ), (1/500000000000 : ℚ)], ![(2241546613651/1000000000000 : ℚ), (1631720188177/1000000000000 : ℚ), (1823545968707/1000000000000 : ℚ), (1643140606989/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ)], ![(14503367473/12500000000 : ℚ), (293888935193/200000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (1655020054843/1000000000000 : ℚ), (1/500000000000 : ℚ)], ![(1469444681761/1000000000000 : ℚ), (232053878261/200000000000 : ℚ), (1655020054849/1000000000000 : ℚ), (1/1000000000000 : ℚ), (1/500000000000 : ℚ), (1/500000000000 : ℚ)]]
  nu := ![![(4 : ℚ), (0 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ)], ![(4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ)], ![(0 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ)], ![(4 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ), (4 : ℚ), (4 : ℚ)], ![(0 : ℚ), (67896395018572812802313881/7812500000000000000000000 : ℚ), (8636968573/1953125000000000000000000 : ℚ), (1085802713257635075769846399/125000000000000000000000000 : ℚ), (1075379931065774011483178101/125000000000000000000000000 : ℚ), (225786459013336472173381119/25000000000000000000000000 : ℚ)], ![(0 : ℚ), (2658972500111215540666002287/125000000000000000000000000 : ℚ), (1643048836489985126099867131/125000000000000000000000000 : ℚ), (98080913463/25000000000000000000000000 : ℚ), (2774044106948968715588737159/125000000000000000000000000 : ℚ), (625770984063084186487481341/50000000000000000000000000 : ℚ)], ![(5317945044378643925306633627/250000000000000000000000000 : ℚ), (0 : ℚ), (554808824766054287042089141/25000000000000000000000000 : ℚ), (528787015597/125000000000000000000000000 : ℚ), (410762212600656280562004767/31250000000000000000000000 : ℚ), (195553433192063546996616493/15625000000000000000000000 : ℚ)], ![(33948197669482111630519721/3906250000000000000000000 : ℚ), (0 : ℚ), (33605622931211837992523909/3906250000000000000000000 : ℚ), (542901358351555010692244929/62500000000000000000000000 : ℚ), (71717638159/12500000000000000000000000 : ℚ), (564466149100740161701216263/62500000000000000000000000 : ℚ)], ![(365264521263087707513746773/31250000000000000000000000 : ℚ), (450936907719472861613329667/25000000000000000000000000 : ℚ), (0 : ℚ), (88822338563828956893961493/7812500000000000000000000 : ℚ), (2342314834036578468172985907/125000000000000000000000000 : ℚ), (2868057993211/500000000000000000000000000 : ℚ)], ![(4509369086821815683182301487/250000000000000000000000000 : ℚ), (73052904241596476496646573/6250000000000000000000000 : ℚ), (2342314834060210205930039113/125000000000000000000000000 : ℚ), (284231483407061419256835943/25000000000000000000000000 : ℚ), (0 : ℚ), (3172234655651/500000000000000000000000000 : ℚ)], ![(13262133817456802798509203601/500000000000000000000000000 : ℚ), (6704712001558166990809105271/250000000000000000000000000 : ℚ), (0 : ℚ), (1165515128939/125000000000000000000000000 : ℚ), (6923237956313438455421539633/250000000000000000000000000 : ℚ), (10043222174217/1000000000000000000000000000 : ℚ)], ![(13409424033293859309906748903/500000000000000000000000000 : ℚ), (1326213377756715907748981243/50000000000000000000000000 : ℚ), (6923237956387008999713788789/250000000000000000000000000 : ℚ), (0 : ℚ), (680004934641/50000000000000000000000000 : ℚ), (1836508809013/200000000000000000000000000 : ℚ)]]
  Del := ![(1/70000000000000 : ℚ), (1/70000000000000 : ℚ), (1/70000000000000 : ℚ), (1/70000000000000 : ℚ), (1111388716013017/38281250000000000000000000000 : ℚ), (3513962126118893/122500000000000000000000000000 : ℚ), (17411216070304897/612500000000000000000000000000 : ℚ), (437761541890321/15312500000000000000000000000 : ℚ), (70558999310304111/2450000000000000000000000000000 : ℚ), (70729725625107351/2450000000000000000000000000000 : ℚ), (2552557434677577/87500000000000000000000000000 : ℚ), (7102106858421201/245000000000000000000000000000 : ℚ)]
  aw := ![![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ)], ![(422781197451/500000000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (10554209461/8000000000 : ℚ)], ![(0 : ℚ), (164909523773/125000000000 : ℚ)], ![(52847649827/62500000000 : ℚ), (0 : ℚ)], ![(0 : ℚ), (596886300357/500000000000 : ℚ)], ![(0 : ℚ), (596886300361/500000000000 : ℚ)], ![(810042394697/1000000000000 : ℚ), (572135620953/500000000000 : ℚ)], ![(810042394703/1000000000000 : ℚ), (114427124191/100000000000 : ℚ)]]
  L := ![![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(84755040529/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-2648594859/31250000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-23648366417/100000000000 : ℚ), (62930391221/1000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(12029519137/1000000000000 : ℚ), (-22463789219/125000000000 : ℚ), (0 : ℚ), (0 : ℚ), (19841038517/200000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-169983435299/250000000000 : ℚ), (-1472377151/15625000000 : ℚ), (-679933745767/1000000000000 : ℚ), (94232135433/1000000000000 : ℚ), (-185260129663/1000000000000 : ℚ), (8207916967/200000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(-12445432391/125000000000 : ℚ), (-506702233659/1000000000000 : ℚ), (49781727537/500000000000 : ℚ), (-253351117961/500000000000 : ℚ), (-123712614891/500000000000 : ℚ), (-8769998271/31250000000 : ℚ), (-9591234527/250000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-118241830737/500000000000 : ℚ), (-15732597859/250000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-91797041617/500000000000 : ℚ), (460042850387/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (-1503689977/125000000000 : ℚ), (-179710317231/1000000000000 : ℚ), (0 : ℚ), (0 : ℚ), (-6946400447/1000000000000 : ℚ), (-94962397483/250000000000 : ℚ), (-1076356977/100000000000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-506346043447/1000000000000 : ℚ), (-84887474991/1000000000000 : ℚ), (-51333085319/250000000000 : ℚ), (-70814798021/250000000000 : ℚ), (-27840573849/50000000000 : ℚ), (72291827007/1000000000000 : ℚ), (1 : ℚ), (0 : ℚ)],
      ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (143946153999/1000000000000 : ℚ), (-135075130021/1000000000000 : ℚ), (29826136989/1000000000000 : ℚ), (-583136721797/1000000000000 : ℚ), (501950761/250000000000 : ℚ), (-334141251069/1000000000000 : ℚ), (23/500000000000 : ℚ), (1 : ℚ)]]
  D := ![(55450904889/500000000000 : ℚ), (7677343103/125000000000 : ℚ), (27725452867/250000000000 : ℚ), (30709372393/500000000000 : ℚ), (228537917419/1000000000000 : ℚ), (14137976901/100000000000 : ℚ), (14413238317/62500000000 : ℚ), (119383911333/1000000000000 : ℚ), (195498391929/1000000000000 : ℚ), (126369794337/1000000000000 : ℚ), (115647388319/1000000000000 : ℚ), (4259485393/1000000000000 : ℚ)]
  lam := (18921/500000 : ℚ)
  eps := (21/1000000000000 : ℚ)
  betaG := (727294863/1000000000000 : ℚ)

set_option maxHeartbeats 0 in
theorem compLocal_ok : compLocal.check = true := by decide +kernel


/-- The certified lower bound of `compLocal` exceeds Rt2² = 0.298727065². -/
theorem compLocal_consts :
    ((298727065 : ℚ) / 10 ^ 9) ^ 2 < compLocal.Ctot - compLocal.Dtot - compLocal.betaG * compLocal.rho +
      min 0 (compLocal.lam - compLocal.eps - compLocal.Ktot * compLocal.rho) * compLocal.rho ^ 2 := by
  decide +kernel

/-- KERNEL-CHECKED EXCLUSION OF THE COMPETITOR NEIGHBOURHOOD.
    Let x ∈ ℝ¹² be the displacement of the six centers from the rational
    reference of the competing local minimum (covering radius ≈ 0.2989515),
    with Euclidean norm at most 1/70.  Then no covering of the closed unit
    square by the displaced configuration has radius at most 0.298727065. -/
theorem comp_excluded (x : V) (hx : nsq x ≤ ((1 : ℝ) / 70) ^ 2) (r : ℝ)
    (hcov : ∀ y : RealPoint, inUnitSquare y → ∃ m : Fin 6, sqDist y (cfg compLocal.Fr x m) ≤ r ^ 2) :
    ((298727065 : ℝ) / 10 ^ 9) ^ 2 < r ^ 2 := by
  have hrho : (compLocal.rho : ℝ) = 1 / 70 := by
    simp only [compLocal]
    norm_num
  have h := LocalCert.excl compLocal compLocal_ok _ compLocal_consts x (by rw [hrho]; exact hx) r hcov
  push_cast at h
  exact h

#print axioms LocalCert.sound
#print axioms msLocal_ok
#print axioms ms_local_optimality
#print axioms ms_local_loc
#print axioms LocalCert.excl
#print axioms compLocal_ok
#print axioms comp_excluded

end P6L
