
/-! # Part M: assembly of the unconditional finite non-attainment theorem -/

namespace P6M

open P6X (Box6 NRect zIn Good SC)

/-- The threshold Rt2 = Ln / Ld = 0.298727065. -/
def Ln : ℕ := 298727065
def Ld : ℕ := 1000000000

/-- The localization goal: the conclusion of `P6R.LocAt`. -/
def LocGoal (G : Fin 6 → ℝ × ℝ) : Prop :=
  ∃ b : Bool × Bool × Bool, ∃ π : Equiv.Perm (Fin 6),
    ∀ i, P6R.inRect (P6R.msBox i) (P6R.symm b (G (π i)))

/-! ## Bridges between the copies of the basic definitions -/

theorem sqDist_XR (x y : ℝ × ℝ) : P6X.sqDist x y = P6R.sqDist x y := rfl
theorem sqDist_LR (x y : ℝ × ℝ) : P6L.sqDist x y = P6R.sqDist x y := rfl
theorem sq_XR (x : ℝ × ℝ) : P6X.inUnitSquare x ↔ P6R.inUnitSquare x := Iff.rfl
theorem sq_LR (x : ℝ × ℝ) : P6L.inUnitSquare x ↔ P6R.inUnitSquare x := Iff.rfl

/-! ## Symmetry facts -/

def binv (b : Bool × Bool × Bool) : Bool × Bool × Bool := if b.1 then (b.1, b.2.2, b.2.1) else b

theorem symm_binv (b : Bool × Bool × Bool) (x : ℝ × ℝ) :
    P6R.symm (binv b) (P6R.symm b x) = x := by
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [binv, P6R.symm]

theorem symm_coord (b : Bool × Bool × Bool) (p q : ℝ × ℝ) (e : ℝ)
    (h1 : |p.1 - q.1| ≤ e) (h2 : |p.2 - q.2| ≤ e) :
    |(P6R.symm b p).1 - (P6R.symm b q).1| ≤ e ∧ |(P6R.symm b p).2 - (P6R.symm b q).2| ≤ e := by
  rw [abs_le] at h1 h2
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp only [P6R.symm, abs_le] <;>
    simp <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

def symmQ (b : Bool × Bool × Bool) (p : ℚ × ℚ) : ℚ × ℚ :=
  ((if b.2.1 then 1 - (if b.1 then p.2 else p.1) else (if b.1 then p.2 else p.1)),
   (if b.2.2 then 1 - (if b.1 then p.1 else p.2) else (if b.1 then p.1 else p.2)))

theorem symmQ_cast (b : Bool × Bool × Bool) (p : ℚ × ℚ) :
    P6R.symm b (((p.1 : ℚ) : ℝ), ((p.2 : ℚ) : ℝ)) = (((symmQ b p).1 : ℝ), ((symmQ b p).2 : ℝ)) := by
  obtain ⟨s, fx, fy⟩ := b
  cases s <;> cases fx <;> cases fy <;> simp [symmQ, P6R.symm]

/-! ## Acceptance boxes are good -/

def HA : ℚ := 577 / 1000000

/-- The reference point (12-digit Melissen--Schuur configuration) as a real configuration. -/
noncomputable def FrR (k : Fin 6) : ℝ × ℝ := (((P6L.msLocal.Fr k).1 : ℝ), ((P6L.msLocal.Fr k).2 : ℝ))

/-- Box `A` lies within `HA` (per coordinate) of the image `symm b (Fr (π i))`. -/
def accOK (A : Box6) (b : Bool × Bool × Bool) (π : Equiv.Perm (Fin 6)) : Bool :=
  decide (∀ i : Fin 6,
    ((symmQ b (P6L.msLocal.Fr (π i))).1 - HA) * SC ≤ ((A.get i).x0 : ℚ) ∧
    ((A.get i).x1 : ℚ) ≤ ((symmQ b (P6L.msLocal.Fr (π i))).1 + HA) * SC ∧
    ((symmQ b (P6L.msLocal.Fr (π i))).2 - HA) * SC ≤ ((A.get i).y0 : ℚ) ∧
    ((A.get i).y1 : ℚ) ≤ ((symmQ b (P6L.msLocal.Fr (π i))).2 + HA) * SC)

/-- The rounded robust-box centers are close to the 12-digit reference. -/
theorem center_close : ∀ k : Fin 6,
    |(P6L.msLocal.Fr k).1 - (P6R.msCenter k).1| ≤ 1 / 2000 - 1 / 2700 ∧
    |(P6L.msLocal.Fr k).2 - (P6R.msCenter k).2| ≤ 1 / 2000 - 1 / 2700 := by
  decide +kernel

theorem SC_posR : (0 : ℝ) < (SC : ℝ) := by unfold SC; norm_num

theorem acc_good (A : Box6) (b : Bool × Bool × Bool) (π : Equiv.Perm (Fin 6))
    (hA : accOK A b π = true) : Good Ln Ld LocGoal A := by
  intro G hG r hr _ hcov
  simp only [accOK, decide_eq_true_eq] at hA
  -- the transformed configuration
  set H : Fin 6 → ℝ × ℝ := fun k => P6R.symm (binv b) (G (π.symm k)) with hH
  -- coordinates of G are within HA of the image of the reference
  have hS := SC_posR
  have hG' : ∀ i, |(G i).1 - ((symmQ b (P6L.msLocal.Fr (π i))).1 : ℝ)| ≤ (HA : ℝ) ∧
      |(G i).2 - ((symmQ b (P6L.msLocal.Fr (π i))).2 : ℝ)| ≤ (HA : ℝ) := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := hA i
    obtain ⟨z1, z2, z3, z4⟩ := hG i
    have c1 : (((symmQ b (P6L.msLocal.Fr (π i))).1 - HA) * SC : ℝ) ≤ ((A.get i).x0 : ℝ) := by
      exact_mod_cast a1
    have c2 : ((A.get i).x1 : ℝ) ≤ (((symmQ b (P6L.msLocal.Fr (π i))).1 + HA) * SC : ℝ) := by
      exact_mod_cast a2
    have c3 : (((symmQ b (P6L.msLocal.Fr (π i))).2 - HA) * SC : ℝ) ≤ ((A.get i).y0 : ℝ) := by
      exact_mod_cast a3
    have c4 : ((A.get i).y1 : ℝ) ≤ (((symmQ b (P6L.msLocal.Fr (π i))).2 + HA) * SC : ℝ) := by
      exact_mod_cast a4
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  -- H is within HA of the reference
  have hHc : ∀ k, |(H k).1 - (FrR k).1| ≤ (HA : ℝ) ∧ |(H k).2 - (FrR k).2| ≤ (HA : ℝ) := by
    intro k
    have hk := hG' (π.symm k)
    rw [Equiv.apply_symm_apply] at hk
    have hF : FrR k = P6R.symm (binv b) (P6R.symm b (FrR k)) := (symm_binv b _).symm
    rw [hF]
    apply symm_coord
    · have := symmQ_cast b (P6L.msLocal.Fr k)
      simp only [FrR]; rw [this]; exact hk.1
    · have := symmQ_cast b (P6L.msLocal.Fr k)
      simp only [FrR]; rw [this]; exact hk.2
  -- the displacement vector for the local certificate
  let x : P6L.V := fun i => if i.val % 2 = 0 then (H ⟨i.val / 2, by omega⟩).1 - (FrR ⟨i.val / 2, by omega⟩).1
    else (H ⟨i.val / 2, by omega⟩).2 - (FrR ⟨i.val / 2, by omega⟩).2
  have hxH : P6L.cfg P6L.msLocal.Fr x = H := by
    funext m
    have e0 : (2 * m.val + 0) / 2 = m.val := by omega
    have e1 : (2 * m.val + 1) / 2 = m.val := by omega
    have f0 : (2 * m.val + 0) % 2 = 0 := by omega
    have f1 : (2 * m.val + 1) % 2 = 1 := by omega
    simp only [P6L.cfg, P6L.idx, x, Fin.val_zero, Fin.val_one, e0, e1, f0, f1]
    simp [FrR]
  have hxb : ∀ i, |x i| ≤ (HA : ℝ) := by
    intro i
    simp only [x]
    split_ifs
    · exact (hHc _).1
    · exact (hHc _).2
  have hnsq : P6L.nsq x ≤ ((1 : ℝ) / 500) ^ 2 := by
    have h1 : ∀ i, x i ^ 2 ≤ (HA : ℝ) ^ 2 := fun i => by
      have := hxb i
      have h0 : (0 : ℝ) ≤ (HA : ℝ) := by unfold HA; norm_num
      nlinarith [abs_nonneg (x i), sq_abs (x i)]
    unfold P6L.nsq
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin 12, (HA : ℝ) ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
      _ ≤ ((1 : ℝ) / 500) ^ 2 := by simp [HA]; norm_num
  -- coverage by H at radius |r|
  have hcovH : ∀ y : P6L.RealPoint, P6L.inUnitSquare y →
      ∃ m : Fin 6, P6L.sqDist y (P6L.cfg P6L.msLocal.Fr x m) ≤ |r| ^ 2 := by
    intro y hy
    rw [hxH, sq_abs]
    have := P6R.cover_transfer (binv b) π.symm G r hcov y hy
    exact this
  have hr' : |r| ≤ (298727065 : ℝ) / 10 ^ 9 := by
    have hLd : (0 : ℝ) < (Ld : ℝ) := by unfold Ld; norm_num
    have : r ^ 2 ≤ ((298727065 : ℝ) / 10 ^ 9) ^ 2 := by
      have e : ((298727065 : ℝ) / 10 ^ 9) ^ 2 = (Ln : ℝ) ^ 2 / (Ld : ℝ) ^ 2 := by
        unfold Ln Ld; norm_num
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [abs_nonneg r, sq_abs r]
  have hloc := P6L.ms_local_loc x hnsq |r| (abs_nonneg r) hr' hcovH
  refine ⟨binv b, π.symm, fun k => ?_⟩
  obtain ⟨ck1, ck2⟩ := center_close k
  have ck1' : |((P6L.msLocal.Fr k).1 : ℝ) - ((P6R.msCenter k).1 : ℝ)| ≤ 1 / 2000 - 1 / 2700 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ck1
    push_cast at h
    exact h
  have ck2' : |((P6L.msLocal.Fr k).2 : ℝ) - ((P6R.msCenter k).2 : ℝ)| ≤ 1 / 2000 - 1 / 2700 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ck2
    push_cast at h
    exact h
  have hx0 := hloc (P6L.idx k 0)
  have hx1 := hloc (P6L.idx k 1)
  have e0 : x (P6L.idx k 0) = (H k).1 - (FrR k).1 := by
    simp only [x, P6L.idx, Fin.val_zero]
    have : (2 * k.val + 0) % 2 = 0 := by omega
    simp only [this, ite_true]
    have : (⟨(2 * k.val + 0) / 2, by omega⟩ : Fin 6) = k := by ext; simp
    rw [this]
  have e1 : x (P6L.idx k 1) = (H k).2 - (FrR k).2 := by
    simp only [x, P6L.idx, Fin.val_one]
    have : (2 * k.val + 1) % 2 = 1 := by omega
    simp only [this]
    have : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 6) = k := by ext; simp; omega
    simp only [this]
    rfl
  rw [e0] at hx0
  rw [e1] at hx1
  simp only [FrR] at hx0 hx1
  rw [abs_le] at hx0 hx1 ck1' ck2'
  simp only [P6R.inRect, P6R.msBox, P6R.boxHalf]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx0.1, hx0.2, hx1.1, hx1.2, ck1'.1, ck1'.2, ck2'.1, ck2'.2]

/-! ## Acceptance boxes of the global certificate -/

def mkPerm (f g : Fin 6 → Fin 6) (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 6) := ⟨f, g, h1, h2⟩

def perm0 : Equiv.Perm (Fin 6) := mkPerm ![5, 3, 0, 2, 4, 1] ![2, 5, 3, 1, 4, 0] (by decide) (by decide)
def perm1 : Equiv.Perm (Fin 6) := mkPerm ![0, 2, 5, 3, 1, 4] ![0, 4, 1, 3, 5, 2] (by decide) (by decide)
def perm2 : Equiv.Perm (Fin 6) := mkPerm ![5, 0, 4, 2, 1, 3] ![1, 4, 3, 5, 2, 0] (by decide) (by decide)
def perm3 : Equiv.Perm (Fin 6) := mkPerm ![3, 2, 5, 1, 4, 0] ![5, 3, 1, 0, 4, 2] (by decide) (by decide)

theorem globAcc_good (Goal : (Fin 6 → ℝ × ℝ) → Prop) (hG : ∀ G, LocGoal G → Goal G) :
    ∀ A ∈ P6X.globAcc, Good Ln Ld Goal A := by
  have mono : ∀ A, Good Ln Ld LocGoal A → Good Ln Ld Goal A :=
    fun A h F hF r hr ha hc => hG F (h F hF r hr ha hc)
  intro A hA
  simp only [P6X.globAcc, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact mono _ (acc_good _ (false, false, false) perm0 (by decide +kernel))
  · exact mono _ (acc_good _ (false, false, true) perm1 (by decide +kernel))
  · exact mono _ (acc_good _ (true, false, false) perm2 (by decide +kernel))
  · exact mono _ (acc_good _ (true, false, true) perm3 (by decide +kernel))

/-! ## Localization and finite non-attainment -/

theorem Rt2_eq : ((P6R.Rt2 : ℚ) : ℝ) = (Ln : ℝ) / Ld := by
  unfold P6R.Rt2 Ln Ld; push_cast; norm_num

/-- LOCALIZATION, assuming the conclusion of the global certificate. -/
theorem locAt_of_glob (hglob : Good Ln Ld LocGoal P6X.globRoot) :
    P6R.LocAt ((P6R.Rt2 : ℚ) : ℝ) := by
  intro F hFQ r hr0 hrR hcov
  rw [Rt2_eq] at hrR
  have hLd : (0 : ℝ) < (Ld : ℝ) := by unfold Ld; norm_num
  have hr3 : r ≤ (3 : ℝ) / 10 := by
    have : (Ln : ℝ) / Ld ≤ 3 / 10 := by unfold Ln Ld; norm_num
    linarith
  obtain ⟨π, hanc, hcov2⟩ := P6X.anchor_relabel F r hr0 hr3 hcov
  have hz : ∀ k, zIn (P6X.globRoot.get k) (F (π k)) := fun k =>
    P6X.rootOK_sound Ln Ld P6X.globRoot P6X.globRoot_ok k (F (π k)) (hFQ (π k)) r hr0 hrR (hanc k)
  have hrr : (Ld : ℝ) ^ 2 * r ^ 2 ≤ (Ln : ℝ) ^ 2 := by
    have h1 : r * Ld ≤ Ln := by rwa [le_div_iff₀ hLd] at hrR
    have h2 : 0 ≤ r * Ld := mul_nonneg hr0 hLd.le
    nlinarith
  obtain ⟨b, σ, hb⟩ := hglob (fun k => F (π k)) hz r hrr hanc hcov2
  exact ⟨b, σ.trans π, fun i => hb i⟩

/-- UNCONDITIONAL FINITE NON-ATTAINMENT FOR p = 6, assuming the conclusion of
    the global certificate (discharged by the kernel-checked certificate). -/
theorem p6_nonattain_of_glob (hglob : Good Ln Ld LocGoal P6X.globRoot) :
    ∀ V : Set P6R.RealPoint, V.Finite → V ⊆ P6R.unitSquare →
      P6R.rho6 V < P6R.rho6 P6R.unitSquare :=
  P6R.p6_nonattain_of_loc ((P6R.Rt2 : ℚ) : ℝ) P6R.msPointHi P6R.msPointHi_in_square
    (by unfold P6R.Rt2; norm_num) P6R.area_cover_Rt2 (locAt_of_glob hglob)

end P6M
