/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.MetricWuPlanes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetricWuPlanesTest

open WuPlane

/-! ### Lines of the real plane -/

-- The real plane is the plane over `ℝ` with strict betweenness.
example : realPlane.toWuStructure = coordinatePlane ℝ := rfl

private noncomputable abbrev line (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : CoordinateLine ℝ :=
  CoordinateLine.ofEquation a b c h

@[simp]
private theorem inc_line {a b c : ℝ} {h : a ≠ 0 ∨ b ≠ 0} {P : ℝ × ℝ} :
    realPlane.Inc P (line a b c h) ↔ a * P.1 + b * P.2 + c = 0 :=
  Iff.rfl

/-- The line `y = 0`. -/
private noncomputable abbrev xAxis : CoordinateLine ℝ := line 0 1 0 (Or.inr one_ne_zero)
/-- The line `x = 0`. -/
private noncomputable abbrev yAxis : CoordinateLine ℝ := line 1 0 0 (Or.inl one_ne_zero)
/-- The line `x = 1`. -/
private noncomputable abbrev xOne : CoordinateLine ℝ := line 1 0 (-1) (Or.inl one_ne_zero)
/-- The line `y = 1`. -/
private noncomputable abbrev yOne : CoordinateLine ℝ := line 0 1 (-1) (Or.inr one_ne_zero)
/-- The line `x + y = 1`. -/
private noncomputable abbrev sumOne : CoordinateLine ℝ := line 1 1 (-1) (Or.inl one_ne_zero)
/-- The line `x + y = 2`. -/
private noncomputable abbrev sumTwo : CoordinateLine ℝ := line 1 1 (-2) (Or.inl one_ne_zero)

/-- Distinct lines with the same normal vector are parallel. -/
private theorem parallel_line {a b c c' : ℝ} {h h' : a ≠ 0 ∨ b ≠ 0} (hc : c ≠ c') :
    realPlane.Parallel (line a b c h) (line a b c' h') :=
  Or.inr fun ⟨P, h₁, h₂⟩ ↦ hc (by rw [inc_line] at h₁ h₂; linarith)

/-- Lines differ if a point lies on one and not on the other. -/
private theorem line_ne {k m : CoordinateLine ℝ} {P : ℝ × ℝ} (hk : realPlane.Inc P k)
    (hm : ¬ realPlane.Inc P m) : k ≠ m :=
  fun h ↦ hm (h ▸ hk)

/-! ### Parallel lines, collinear points and isotropic lines -/

-- Lines with no common point are parallel, and so is every line with itself.
example : realPlane.Parallel yOne xAxis := parallel_line (by norm_num)

example : realPlane.Parallel xAxis xAxis := Or.inl rfl

-- Distinct lines with a common point are not parallel.
example : ¬ realPlane.Parallel xAxis yAxis := by
  rintro (h | h)
  · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num) h
  · exact h ⟨(0, 0), by norm_num, by norm_num⟩

example : realPlane.Collinear (0, 0) (1, 1) (2, 2) :=
  ⟨line 1 (-1) 0 (Or.inl one_ne_zero), by norm_num, by norm_num, by norm_num⟩

/-- `(0, 0)`, `(1, 0)` and `(0, 1)` are not collinear. -/
private theorem not_collinear_unit :
    ¬ realPlane.Collinear ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
  rintro ⟨⟨_, a, b, c, hab, rfl⟩, h₁, h₂, h₃⟩
  have h₁ : a * 0 + b * 0 + c = 0 := h₁
  have h₂ : a * 1 + b * 0 + c = 0 := h₂
  have h₃ : a * 0 + b * 1 + c = 0 := h₃
  rcases hab with h | h
  · exact h (by linarith)
  · exact h (by linarith)

-- Over `ℂ`, the line `x + i y = 0` is isotropic, since `1 · 1 + i · i = 0`.
example : (coordinatePlane ℂ).IsIsotropic
    (CoordinateLine.ofEquation 1 Complex.I 0 (Or.inl one_ne_zero)) :=
  ⟨1, Complex.I, 0, 1, Complex.I, 0, rfl, rfl, by simp⟩

/-- Over `ℝ`, the line `y = 0` is not isotropic: all its equations are `b y = 0` with `b ≠ 0`. -/
private theorem not_isIsotropic_xAxis : ¬ realPlane.IsIsotropic xAxis := by
  rintro ⟨a₀, b₀, c₀, a₁, b₁, c₁, h₀, h₁, h⟩
  have e₀ := Set.ext_iff.mp h₀
  have e₁ := Set.ext_iff.mp h₁
  have c₀0 : a₀ * 0 + b₀ * 0 + c₀ = 0 := (e₀ (0, 0)).mp (by norm_num)
  have a₀0 : a₀ * 1 + b₀ * 0 + c₀ = 0 := (e₀ (1, 0)).mp (by norm_num)
  have b₀0 : a₀ * 0 + b₀ * 1 + c₀ ≠ 0 := fun h' ↦ by simpa using (e₀ (0, 1)).mpr h'
  have c₁0 : a₁ * 0 + b₁ * 0 + c₁ = 0 := (e₁ (0, 0)).mp (by norm_num)
  have a₁0 : a₁ * 1 + b₁ * 0 + c₁ = 0 := (e₁ (1, 0)).mp (by norm_num)
  have b₁0 : a₁ * 0 + b₁ * 1 + c₁ ≠ 0 := fun h' ↦ by simpa using (e₁ (0, 1)).mpr h'
  have hb₀ : b₀ ≠ 0 := fun hb ↦ b₀0 (by linarith)
  have hb₁ : b₁ ≠ 0 := fun hb ↦ b₁0 (by linarith)
  have ha₀ : a₀ = 0 := by linarith
  rw [ha₀, zero_mul, zero_add] at h
  exact mul_ne_zero hb₀ hb₁ h

/-! ### Some axioms of metric Wu planes in the real plane -/

-- (I-2): every line of the real plane contains two distinct points.
example : ∀ ℓ : CoordinateLine ℝ, ∃ A B : ℝ × ℝ, A ≠ B ∧ realPlane.Inc A ℓ ∧ realPlane.Inc B ℓ := by
  rintro ⟨_, a, b, c, hab, rfl⟩
  rcases hab with ha | hb
  · refine ⟨(-c / a, 0), (-(b + c) / a, 1), by simp, ?_, ?_⟩
    · change a * (-c / a) + b * 0 + c = 0
      field_simp
      ring
    · change a * (-(b + c) / a) + b * 1 + c = 0
      field_simp
      ring
  · refine ⟨(0, -c / b), (1, -(a + c) / b), by simp, ?_, ?_⟩
    · change a * 0 + b * (-c / b) + c = 0
      field_simp
      ring
    · change a * 1 + b * (-(a + c) / b) + c = 0
      field_simp
      ring

-- (I-3): there are three distinct points that are not collinear.
example : ∃ A B C : ℝ × ℝ, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ¬ realPlane.Collinear A B C :=
  ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, not_collinear_unit⟩

-- (O-1): orthogonality is symmetric.
example (ℓ m : CoordinateLine ℝ) : realPlane.Perp ℓ m ↔ realPlane.Perp m ℓ := by
  constructor <;> rintro ⟨a₀, b₀, c₀, a₁, b₁, c₁, h₀, h₁, h⟩ <;>
    exact ⟨a₁, b₁, c₁, a₀, b₀, c₀, h₁, h₀, by linarith [mul_comm a₀ a₁, mul_comm b₀ b₁]⟩

-- (O-4): through every point passes a line that is not isotropic, the vertical line.
example (O : ℝ × ℝ) : ∃ ℓ : CoordinateLine ℝ, realPlane.Inc O ℓ ∧ ¬ realPlane.IsIsotropic ℓ := by
  refine ⟨line 1 0 (-O.1) (Or.inl one_ne_zero), by simp, ?_⟩
  rintro ⟨a₀, b₀, c₀, a₁, b₁, c₁, h₀, h₁, h⟩
  have e₀ := Set.ext_iff.mp h₀
  have e₁ := Set.ext_iff.mp h₁
  have p₀ : a₀ * O.1 + b₀ * 0 + c₀ = 0 := (e₀ (O.1, 0)).mp (by simp)
  have q₀ : a₀ * O.1 + b₀ * 1 + c₀ = 0 := (e₀ (O.1, 1)).mp (by simp)
  have r₀ : a₀ * (O.1 + 1) + b₀ * 0 + c₀ ≠ 0 := fun h' ↦ by simpa using (e₀ (O.1 + 1, 0)).mpr h'
  have p₁ : a₁ * O.1 + b₁ * 0 + c₁ = 0 := (e₁ (O.1, 0)).mp (by simp)
  have q₁ : a₁ * O.1 + b₁ * 1 + c₁ = 0 := (e₁ (O.1, 1)).mp (by simp)
  have r₁ : a₁ * (O.1 + 1) + b₁ * 0 + c₁ ≠ 0 := fun h' ↦ by simpa using (e₁ (O.1 + 1, 0)).mpr h'
  have hb₀ : b₀ = 0 := by linarith
  have hb₁ : b₁ = 0 := by linarith
  have ha₀ : a₀ ≠ 0 := fun ha ↦ r₀ (by rw [ha] at p₀ ⊢; linarith)
  have ha₁ : a₁ ≠ 0 := fun ha ↦ r₁ (by rw [ha] at p₁ ⊢; linarith)
  rw [hb₀, zero_mul, add_zero] at h
  exact mul_ne_zero ha₀ ha₁ h

/-! ### The infinity schema -/

-- The plane over `ℝ` satisfies (InfLines); the plane over `ZMod 3` does not.
example : (coordinatePlane ℝ).InfLines :=
  (coordinatePlane_infLines_iff_charZero ℝ).mpr inferInstance

example : ¬ (coordinatePlane (ZMod 3)).InfLines := by
  rw [coordinatePlane_infLines_iff_charZero]
  intro h
  exact (Nat.cast_ne_zero (R := ZMod 3)).mpr (by norm_num : (3 : ℕ) ≠ 0) (ZMod.natCast_self 3)

-- The page's example: the schema as the source prints it fails in the real plane.
example : ¬ realPlane.PrintedInfLines := by
  intro h
  let a : ℕ → ℝ × ℝ := fun n ↦ if n % 2 = 1 then (1, 0) else (0, 0)
  obtain ⟨h₁, h₂, h₃⟩ := (realPlane_infLinesStep_cycle (ℓ := xAxis) (fun P ↦ by simp) a).mpr
    ⟨rfl, rfl, rfl⟩
  refine h 1 3 le_rfl (by decide) (0, 0) (1, 1) (0, -1) xAxis ?_ (by norm_num) (by norm_num)
    (by norm_num) a h₁ (fun n hn hn3 ↦ ?_) rfl
  · rintro ⟨⟨_, a, b, c, hab, rfl⟩, e₁, e₂, e₃⟩
    have e₁ : a * 0 + b * 0 + c = 0 := e₁
    have e₂ : a * 1 + b * 1 + c = 0 := e₂
    have e₃ : a * 0 + b * (-1) + c = 0 := e₃
    rcases hab with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact h₂
    · exact h₃

/-! ### Symmetric points, midpoints and symmetric axes -/

-- With `E = (0, 1)` and `D = (1, 1)`, the construction sends `A = (0, 0)` and `B = (1, 0)` to
-- `C = (2, 0)`.
example : realPlane.IsSymmetricPoint (0, 0) (1, 0) (2, 0) :=
  Or.inr ⟨by simp, xAxis, yOne, yAxis, xOne, sumOne, sumTwo, (0, 1), (1, 1), by norm_num,
    by norm_num, by norm_num, by norm_num, parallel_line (by norm_num), by norm_num, by norm_num,
    by norm_num, parallel_line (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, parallel_line (by norm_num), by norm_num, by norm_num⟩

-- Every point is its own symmetric point with respect to itself, and nothing else is.
example (P C : ℝ × ℝ) : realPlane.IsSymmetricPoint P P C ↔ C = P := by
  simp [WuStructure.IsSymmetricPoint]

-- Every choice in the construction gives `(2, 0)` and no other point.
example (C : ℝ × ℝ) : realPlane.IsSymmetricPoint (0, 0) (1, 0) C ↔ C = (2, 0) := by
  rw [show realPlane.IsSymmetricPoint (0, 0) (1, 0) C ↔ _ from
    coordinatePlane_isSymmetricPoint_iff]
  constructor <;> rintro rfl <;> ext <;> norm_num

/-- With `E = (1, 0)` and `D = (1, 1)`, the symmetric point of `(0, 0)` with respect to `(0, 1)` is
`(0, 2)`. -/
private theorem isSymmetricPoint_zero_two :
    realPlane.IsSymmetricPoint (0, 0) (0, 1) (0, 2) :=
  Or.inr ⟨by simp, yAxis, xOne, xAxis, yOne, sumOne, sumTwo, (1, 0), (1, 1), by norm_num,
    by norm_num, by norm_num, by norm_num, parallel_line (by norm_num), by norm_num, by norm_num,
    by norm_num, parallel_line (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, parallel_line (by norm_num), by norm_num, by norm_num⟩

/-- With `ℓ' = yAxis`, `M' = (0, 1)` and `B' = (0, 2)`, the midpoint of `(0, 0)` and `(2, 0)` is
`(1, 0)`. -/
private theorem isMidpoint_zero_two : realPlane.IsMidpoint (0, 0) (2, 0) (1, 0) :=
  Or.inr ⟨by simp, xAxis, yAxis, sumTwo, sumOne, (0, 1), (0, 2), by norm_num, by norm_num,
    line_ne (P := (0, 1)) (by norm_num) (by norm_num), by norm_num, by norm_num, by simp,
    isSymmetricPoint_zero_two, by norm_num, by norm_num, by norm_num,
    parallel_line (by norm_num), by norm_num, by norm_num⟩

-- The midpoint of a point and itself is the point.
example (P M : ℝ × ℝ) : realPlane.IsMidpoint P P M ↔ M = P := by
  simp [WuStructure.IsMidpoint]

-- In any metric Wu plane, the equal-endpoint construction gives the unique midpoint.
example {Pt Ln : Type*} {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) (A : Pt) :
    ∃! M, S.IsMidpoint A A M := by
  have hA : S.IsMidpoint A A A := Or.inl ⟨rfl, rfl⟩
  exact ⟨A, hA, fun _ hM ↦ hS.isMidpoint_unique hM hA⟩

-- A perpendicular bisector passes through every constructed midpoint, not just its witness.
example {Pt Ln : Type*} {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B M : Pt} {ℓ : Ln}
    (hℓ : S.IsPerpendicularBisector A B ℓ) (hM : S.IsMidpoint A B M) : S.Inc M ℓ := by
  obtain ⟨-, N, _, hN, -, -, hNℓ, -⟩ := hℓ
  exact hS.isMidpoint_unique hN hM ▸ hNℓ

-- Every choice in the construction gives `(1, 0)` and no other point.
example (M : ℝ × ℝ) : realPlane.IsMidpoint (0, 0) (2, 0) M ↔ M = (1, 0) := by
  rw [show realPlane.IsMidpoint (0, 0) (2, 0) M ↔ _ from
    coordinatePlane_isMidpoint_iff two_ne_zero]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂
    ext <;> simp <;> linarith
  · rintro rfl
    ext <;> norm_num

/-- The line `x = 1` is the perpendicular bisector of `(0, 0)` and `(2, 0)`. -/
private theorem isPerpendicularBisector_xOne :
    realPlane.IsPerpendicularBisector (0, 0) (2, 0) xOne :=
  ⟨by simp, (1, 0), xAxis, isMidpoint_zero_two, by norm_num, by norm_num, by norm_num,
    ⟨0, 1, 0, 1, 0, -1, rfl, rfl, by norm_num⟩⟩

-- So `(0, 0)` is the symmetric point of `(2, 0)` with respect to `x = 1`, and `x = 1` is a fold
-- placing `(2, 0)` onto the line `x = 0`.
example : realPlane.Sym (0, 0) xOne (2, 0) := Or.inl isPerpendicularBisector_xOne

example : realPlane.IsFoldOnto xOne (2, 0) yAxis :=
  ⟨(0, 0), Or.inl isPerpendicularBisector_xOne, by norm_num⟩

-- A point of a line is its own symmetric point with respect to the line.
example : realPlane.Sym (1, 0) xOne (1, 0) := Or.inr ⟨rfl, by norm_num⟩

-- Symmetry in the line `y = 0` is the usual reflection.
example : realPlane.Sym (3, -2) xAxis (3, 2) :=
  (coordinatePlane_sym_xAxis_iff two_ne_zero).mpr (by norm_num)

example : ¬ realPlane.Sym (3, 2) xAxis (3, 2) := by
  rw [show realPlane.Sym (3, 2) xAxis (3, 2) ↔ _ from coordinatePlane_sym_xAxis_iff two_ne_zero]
  norm_num

-- A perpendicular bisector needs two distinct points.
example (P : ℝ × ℝ) (ℓ : CoordinateLine ℝ) : ¬ realPlane.IsPerpendicularBisector P P ℓ :=
  fun h ↦ h.1 rfl

/-- The line `y = x`. -/
private noncomputable abbrev diag : CoordinateLine ℝ := line 1 (-1) 0 (Or.inl one_ne_zero)
/-- The line `x + y = 0`. -/
private noncomputable abbrev antidiag : CoordinateLine ℝ := line 1 1 0 (Or.inl one_ne_zero)

-- The line `y = 0` is a symmetric axis of the lines `y = x` and `x + y = 0`: the reflected points
-- of `y = x` lie on `x + y = 0`, and on no other line.
example : realPlane.IsSymmetricAxis xAxis diag antidiag := by
  refine ⟨not_isIsotropic_xAxis, fun m ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have hsym : ∀ A : ℝ × ℝ, realPlane.Sym (A.1, -A.2) xAxis A :=
      fun A ↦ (coordinatePlane_sym_xAxis_iff two_ne_zero).mpr rfl
    have h₀ : realPlane.Inc (0, 0) m := by simpa using h (0, 0) _ (by norm_num) (hsym (0, 0))
    have h₁ : realPlane.Inc (1, -1) m := h (1, 1) _ (by norm_num) (hsym (1, 1))
    obtain ⟨_, a, b, c, hab, rfl⟩ := m
    have h₀ : a * 0 + b * 0 + c = 0 := h₀
    have h₁ : a * 1 + b * (-1) + c = 0 := h₁
    have hc : c = 0 := by linarith
    have hba : b = a := by linarith
    have ha : a ≠ 0 := by rcases hab with h' | h' <;> [exact h'; exact hba ▸ h']
    refine Subtype.ext (Set.ext fun P ↦ ?_)
    change a * P.1 + b * P.2 + c = 0 ↔ 1 * P.1 + 1 * P.2 + 0 = 0
    rw [hc, hba]
    constructor
    · intro hP
      have : a * (P.1 + P.2) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ha]
    · intro hP
      linear_combination a * hP
  · rintro rfl A B hA hB
    obtain rfl := (coordinatePlane_sym_xAxis_iff two_ne_zero).mp hB
    have hA : 1 * A.1 + (-1) * A.2 + 0 = 0 := hA
    change 1 * A.1 + 1 * (-A.2) + 0 = 0
    linarith

-- Symmetric lines and symmetric axes are taken only with respect to a line that is not isotropic,
-- such as the line `x + i y = 0` over `ℂ`.
example (ℓ₁ ℓ₂ : CoordinateLine ℂ) : ¬ (coordinatePlane ℂ).IsSymmetricAxis
    (CoordinateLine.ofEquation 1 Complex.I 0 (Or.inl one_ne_zero)) ℓ₁ ℓ₂ :=
  fun h ↦ h.1 ⟨1, Complex.I, 0, 1, Complex.I, 0, rfl, rfl, by simp⟩

/-! ### The one-sorted structure

In the one-sorted structure on points and lines, `inc` relates a point to a line through it, and
`perp` relates orthogonal lines; neither relates a line to a point. -/

open FirstOrder Language in
example : @Structure.RelMap WuPlane.language _ realPlane.languageStructure 2 LanguageRel.inc
    ![.inl (0, 0), .inr xAxis] :=
  show realPlane.Inc (0, 0) xAxis by norm_num

open FirstOrder Language in
example : ¬ @Structure.RelMap WuPlane.language _ realPlane.languageStructure 2 LanguageRel.inc
    ![.inr xAxis, .inl (0, 0)] :=
  id

open FirstOrder Language in
example : @Structure.RelMap WuPlane.language _ realPlane.languageStructure 2 LanguageRel.perp
    ![.inr xAxis, .inr yAxis] :=
  show realPlane.Perp xAxis yAxis from ⟨0, 1, 0, 1, 0, 0, rfl, rfl, by norm_num⟩

open FirstOrder Language in
example : ¬ @Structure.RelMap WuPlane.language _ realPlane.languageStructure 2 LanguageRel.perp
    ![.inl (0, 0), .inr yAxis] :=
  id

/-! ### Betweenness and the relation closer -/

example : realPlane.Be (0, 0) (1, 0) (2, 0) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, by simp, by simp⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  ext <;> norm_num

-- Betweenness needs three distinct points.
example (P Q : ℝ × ℝ) : ¬ realPlane.Be P P Q := fun h ↦ h.2.1 rfl

-- `(1, 0)` is closer to the line `x = 0` than to `(2, 0)`: reflect `(2, 0)` in `x = 1`.
example : realPlane.Closer (1, 0) yAxis (2, 0) :=
  ⟨(0, 0), (2, 0), xOne, by norm_num, by norm_num, Or.inl isPerpendicularBisector_xOne,
    Or.inr rfl⟩

/-! ### Desargues' second axiom needs `A ≠ A'`

Without the hypothesis `A ≠ A'`, the line `AA'` is any line through `A = A'`, and the statement of
(De-2) fails in the real plane: take `A = A' = (0, 0)`, `B = (1, 0)`, `C = (0, 1)`, `B' = (2, 0)`,
`C' = (0, 3)`, the line `y = x` for `AA'`, the line `y = 0` for `AB`, `A'B'` and `BB'`, and the
line `x = 0` for `AC`, `A'C'` and `CC'`. Then `BC : x + y = 1` and `B'C' : 3 x + 2 y = 6` meet at
`(4, -3)`. -/

example : ¬ ∀ (A B C A' B' C' : ℝ × ℝ) (a b c a' b' c' p q r : CoordinateLine ℝ),
    ¬ realPlane.Collinear A B C → ¬ realPlane.Collinear A' B' C' → B ≠ B' → C ≠ C' →
    realPlane.Inc B a → realPlane.Inc C a → realPlane.Inc A b → realPlane.Inc C b →
    realPlane.Inc A c → realPlane.Inc B c →
    realPlane.Inc B' a' → realPlane.Inc C' a' → realPlane.Inc A' b' → realPlane.Inc C' b' →
    realPlane.Inc A' c' → realPlane.Inc B' c' →
    realPlane.Inc A p → realPlane.Inc A' p → realPlane.Inc B q → realPlane.Inc B' q →
    realPlane.Inc C r → realPlane.Inc C' r →
    realPlane.Parallel c c' → realPlane.Parallel b b' → p ≠ q → q ≠ r → p ≠ r →
    ((∃ O, realPlane.Inc O p ∧ realPlane.Inc O q ∧ realPlane.Inc O r) ∨
      (realPlane.Parallel p q ∧ realPlane.Parallel q r ∧ realPlane.Parallel p r)) →
    realPlane.Parallel a a' := by
  intro h
  have h' := h (0, 0) (1, 0) (0, 1) (0, 0) (2, 0) (0, 3) sumOne yAxis xAxis
    (line 3 2 (-6) (Or.inl (by norm_num))) yAxis xAxis (line 1 (-1) 0 (Or.inl one_ne_zero))
    xAxis yAxis not_collinear_unit ?_ (by simp) (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) (Or.inl rfl)
    (line_ne (P := (1, 1)) (by norm_num) (by norm_num))
    (line_ne (P := (1, 0)) (by norm_num) (by norm_num))
    (line_ne (P := (1, 1)) (by norm_num) (by norm_num))
    (Or.inl ⟨(0, 0), by norm_num, by norm_num, by norm_num⟩)
  · rcases h' with h' | h'
    · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num) h'
    · exact h' ⟨(4, -3), by norm_num, by norm_num⟩
  · rintro ⟨⟨_, a, b, c, hab, rfl⟩, e₁, e₂, e₃⟩
    have e₁ : a * 0 + b * 0 + c = 0 := e₁
    have e₂ : a * 2 + b * 0 + c = 0 := e₂
    have e₃ : a * 0 + b * 3 + c = 0 := e₃
    rcases hab with h | h
    · exact h (by linarith)
    · exact h (by linarith)

/-! ### The real plane is an ordered origami plane -/

-- The full hierarchy of structures follows from `realPlane_isOrderedOrigamiPlane`.
example : realPlane.IsOrderedOrigamiPlane := realPlane_isOrderedOrigamiPlane
example : realPlane.IsEuclideanOrderedMetricWuPlane :=
  realPlane_isOrderedOrigamiPlane.toIsEuclideanOrderedMetricWuPlane
example : realPlane.IsOrderedMetricWuPlane :=
  realPlane_isOrderedOrigamiPlane.toIsOrderedMetricWuPlane
example : realPlane.toWuStructure.IsMetricWuPlane :=
  realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane

-- (H*5) on the concrete `Closer` configuration `(1, 0)`, `yAxis`, `(2, 0)`.
example : ∃ m : CoordinateLine ℝ,
    realPlane.IsFoldOnto m (2, 0) yAxis ∧ realPlane.Inc (1, 0) m :=
  realPlane_isOrderedOrigamiPlane.axiomH5 (2, 0) (1, 0) yAxis
    ⟨(0, 0), (2, 0), xOne, by norm_num, by norm_num, Or.inl isPerpendicularBisector_xOne,
      Or.inr rfl⟩

-- Degenerate (H*5): `P₁ = P₂` lying on `ℓ₁`.
example : ∃ m : CoordinateLine ℝ,
    realPlane.IsFoldOnto m (0, 0) xAxis ∧ realPlane.Inc (0, 0) m :=
  realPlane_isOrderedOrigamiPlane.axiomH5 (0, 0) (0, 0) xAxis
    ⟨(0, 0), (0, 0), xAxis, by norm_num, by norm_num, Or.inr ⟨rfl, by norm_num⟩, Or.inr rfl⟩

-- Degenerate (H*6): `P₁ = P₂ = (1, 1)` with distinct intersecting lines `xAxis` and `yAxis`.
example : ∃ m : CoordinateLine ℝ,
    realPlane.IsFoldOnto m (1, 1) xAxis ∧ realPlane.IsFoldOnto m (1, 1) yAxis := by
  refine realPlane_isOrderedOrigamiPlane.axiomH6 (1, 1) (1, 1) xAxis yAxis
    (by norm_num) (by norm_num) ?_ (Or.inr ?_)
  · rintro (h | h)
    · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num) h
    · exact h ⟨(0, 0), by norm_num, by norm_num⟩
  · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num)

-- Cross-incidence (H*6): `P₁ = (0, 1) ∈ yAxis` and `P₂ = (1, 0) ∈ xAxis`.
example : ∃ m : CoordinateLine ℝ,
    realPlane.IsFoldOnto m (0, 1) xAxis ∧ realPlane.IsFoldOnto m (1, 0) yAxis := by
  refine realPlane_isOrderedOrigamiPlane.axiomH6 (0, 1) (1, 0) xAxis yAxis
    (by norm_num) (by norm_num) ?_ (Or.inl (by simp))
  rintro (h | h)
  · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num) h
  · exact h ⟨(0, 0), by norm_num, by norm_num⟩

-- Beloch cube-root (H*6) configuration: `P₁ = (-1, 0)`, `P₂ = (0, -2)`, `ℓ₁ : x = 1`, `ℓ₂ : y = 2`.
example : ∃ m : CoordinateLine ℝ,
    realPlane.IsFoldOnto m (-1, 0) xOne ∧
    realPlane.IsFoldOnto m (0, -2) (line 0 1 (-2) (Or.inr one_ne_zero)) := by
  refine realPlane_isOrderedOrigamiPlane.axiomH6 (-1, 0) (0, -2) xOne
    (line 0 1 (-2) (Or.inr one_ne_zero)) (by norm_num) (by norm_num) ?_ (Or.inl (by simp))
  rintro (h | h)
  · exact line_ne (P := (1, 0)) (by norm_num) (by norm_num) h
  · exact h ⟨(1, 2), by norm_num, by norm_num⟩

-- No metric Wu plane satisfies the printed infinity schema; in particular `realPlane` does not.
example : ¬ realPlane.PrintedInfLines :=
  realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.not_printedInfLines

-- Points and lines are definable from incidence in `realPlane`.
example : (∀ x : (ℝ × ℝ) ⊕ CoordinateLine ℝ, (∃ P : ℝ × ℝ, x = .inl P) ↔
      ∃ y, @FirstOrder.Language.Structure.RelMap WuPlane.language _
        realPlane.languageStructure 2 LanguageRel.inc ![x, y]) :=
  realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.sorts_definable.1

end MetricWuPlanesTest
