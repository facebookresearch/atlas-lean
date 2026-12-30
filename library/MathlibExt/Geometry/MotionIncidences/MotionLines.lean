/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Crossings
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Lines for ordered pairs of planar points

At height zero the horizontal coordinates are the sum of the points.
The slope is the difference rotated by a quarter turn. Together these
data recover the ordered pair. At any fixed projective point on the line,
the first planar point determines the second.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => (Fin 4 → ℝ)
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The vector on the motion line at height zero in the affine chart. -/
@[expose] public noncomputable def intercept (p q : P) : V :=
  ![p 0 + q 0, p 1 + q 1, 0, 1]

/-- The direction vector of the motion line, normalized to unit height. -/
@[expose] public noncomputable def slope (p q : P) : V :=
  ![q 1 - p 1, p 0 - q 0, 1, 0]

private noncomputable def model (p q : P) : (Fin 2 → ℝ) →ₗ[ℝ] V where
  toFun x := x 0 • intercept p q + x 1 • slope p q
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' t x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
    RingHom.id_apply]

private theorem model_injective (p q : P) : Function.Injective (model p q) := by
  intro x y h
  funext i
  fin_cases i
  · change x 0 = y 0
    simpa [model, slope, intercept] using congrFun h 3
  · change x 1 = y 1
    simpa [model, slope, intercept] using congrFun h 2

/-- The projective line spanned by the intercept and direction for `(p,q)`. -/
public noncomputable def motion (p q : P) : Line :=
  ⟨LinearMap.range (model p q), by
    rw [LinearMap.finrank_range_of_inj (model_injective p q), Module.finrank_pi,
      Fintype.card_fin]⟩

variable {p q p' q' : P} {x : V}

/-- The last two coordinates recover the coefficients in the motion line basis. -/
public theorem mem_motion : x ∈ (motion p q).val ↔
    x = x 3 • intercept p q + x 2 • slope p q := by
  constructor
  · rintro ⟨a, rfl⟩
    simp [model, slope, intercept]
  · intro h
    exact ⟨![x 3, x 2], h.symm⟩

/-- The intercept and the direction both belong to the motion line. -/
public theorem generators (p q : P) :
    intercept p q ∈ (motion p q).val ∧ slope p q ∈ (motion p q).val := by
  constructor <;> rw [mem_motion] <;> simp [intercept, slope]

/-- Distinct ordered pairs of planar points give distinct projective lines. -/
public theorem motion_injective : Function.Injective (fun a : P × P => motion a.1 a.2) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ (h : motion p q = motion p' q')
  obtain ⟨hi, hs⟩ := generators p q
  rw [h, mem_motion] at hi hs
  simp only [intercept, Fin.isValue, Matrix.cons_val, one_smul, slope, zero_smul, add_zero,
    Matrix.vecCons_inj, and_true, zero_add] at hi hs
  obtain ⟨h₀, h₁⟩ := hi
  obtain ⟨h₂, h₃⟩ := hs
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = p' 0
      linarith
    · change p 1 = p' 1
      linarith
  · apply PiLp.ext
    intro i
    fin_cases i
    · change q 0 = q' 0
      linarith
    · change q 1 = q' 1
      linarith

/-- Through any nonzero real vector, a motion line with fixed first
planar point has a unique second planar point if it exists. -/
public theorem unique_second (hx : x ≠ 0) (h : x ∈ (motion p q).val)
    (h' : x ∈ (motion p q').val) : q = q' := by
  rw [mem_motion] at h h'
  have hn : x 3 ^ 2 + x 2 ^ 2 ≠ 0 := by
    intro e
    have ha : x 3 = 0 := by nlinarith [sq_nonneg (x 2)]
    have hb : x 2 = 0 := by nlinarith [sq_nonneg (x 3)]
    rw [ha, hb, zero_smul, zero_smul, add_zero] at h
    exact hx h
  have h₀ := congrFun (h.symm.trans h') 0
  have h₁ := congrFun (h.symm.trans h') 1
  simp only [Fin.isValue, intercept, Matrix.smul_cons, smul_eq_mul, mul_zero, mul_one,
    Matrix.smul_empty, slope, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ hn
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination x 3 * h₀ - x 2 * h₁
  · change _ * q 1 = _ * q' 1
    linear_combination x 2 * h₀ + x 3 * h₁

end MathlibExt.Geometry.MotionIncidences
