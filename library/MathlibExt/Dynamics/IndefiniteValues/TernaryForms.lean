/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.IntegralFrames
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# A standard indefinite form and its unipotent shear

Use symmetric matrices to track limits of forms in varying bases. The standard
matrix represents `2xz - y²`. Adding any multiple of `z²` still gives a form
fixed by the same one-parameter unipotent group.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

export MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
  (quadForm quadForm_congr IsSymm_congr)

/-- Pullback of a real ternary matrix along a linear substitution. -/
abbrev pull (A g : M3) := g.transpose * A * g

/-- Composition of two substitutions, using `Matrix.transpose_mul`. -/
theorem pull_mul (A g f : M3) : pull A (g * f) = pull (pull A g) f := by
  simp only [pull, Matrix.transpose_mul, mul_assoc]

/-- Substitution multiplies the determinant by the square of the determinant
of the substituting matrix, by `Matrix.det_mul`. -/
theorem det_pull (A g : M3) : (pull A g).det = A.det * g.det ^ 2 := by
  rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The symmetric ternary form `2xz - y² + bz²`. -/
def pencil (b : ℝ) : M3 := !![0,0,1; 0,-1,0; 1,0,b]

/-- The standard matrix for `2xz - y²`. -/
def J : M3 := pencil 0

/-- The upper unipotent that acts by `(x,y,z) ↦ (x + ty + t²z/2,y + tz,z)`. -/
def shear (t : ℝ) : M3 := !![1,t,t^2/2; 0,1,t; 0,0,1]

/-- The matrix `pencil b` is symmetric for every real `b`. -/
theorem pencil_symm (b : ℝ) : (pencil b).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pencil]

/-- Each matrix in the pencil has determinant one, by `Matrix.det_fin_three`. -/
theorem pencil_det (b : ℝ) : (pencil b).det = 1 := by
  simp [Matrix.det_fin_three, pencil]

/-- Evaluation of the pencil in coordinates. -/
theorem pencil_value (b : ℝ) (v : V3) :
    quadForm (pencil b) v = 2 * v 0 * v 2 - v 1 ^ 2 + b * v 2 ^ 2 := by
  simp [quadForm, pencil, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Evaluation of the standard form. -/
theorem standard_value (v : V3) : quadForm J v = 2 * v 0 * v 2 - v 1 ^ 2 := by
  simp [J, pencil_value]

/-- The shear has determinant one, by `Matrix.det_fin_three`. -/
theorem shear_det (t : ℝ) : (shear t).det = 1 := by
  simp [Matrix.det_fin_three, shear]

/-- The zero parameter gives the identity. -/
theorem shear_zero : shear 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

/-- Adding two parameters multiplies their shear matrices. -/
theorem shear_add (t u : ℝ) : shear (t + u) = shear t * shear u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The shear fixes every member of the pencil. -/
theorem pencil_shear (b t : ℝ) : pull (pencil b) (shear t) = pencil b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pull, pencil, shear, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- For symmetric ternary matrices equality on every vector implies equality
of all entries, by `QuadraticMap.associated_left_inverse` and the
injectivity of `Matrix.toBilin'`. -/
theorem ext_value {A B : M3} (hA : A.IsSymm) (hB : B.IsSymm)
    (he : ∀ v, quadForm A v = quadForm B v) : A = B := by
  have eq : A.toBilin'.toQuadraticMap = B.toBilin'.toQuadraticMap := by
    ext v
    simpa only [quadForm, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toBilin'_apply'] using he v
  apply Matrix.toBilin'.injective
  have h := congrArg (QuadraticMap.associatedHom ℝ) eq
  rwa [QuadraticMap.associated_left_inverse ℝ (B₁ := A.toBilin')
         (Matrix.isSymm_toBilin'_iff_isSymm.mpr hA).eq,
       QuadraticMap.associated_left_inverse ℝ (B₁ := B.toBilin')
         (Matrix.isSymm_toBilin'_iff_isSymm.mpr hB).eq] at h

/-- The coefficient matrix of `2xz - y²` in the frame `g`. -/
def gram (g : M3) := pull J g

/-- The standard form in a frame is symmetric by `IsSymm_congr`. -/
theorem gram_symm (g : M3) : (gram g).IsSymm := IsSymm_congr _ _ (pencil_symm 0)

/-- The determinant of the standard form in a frame is the squared frame
determinant by `det_pull` and `pencil_det`. -/
theorem gram_det (g : M3) : (gram g).det = g.det ^ 2 := by
  rw [gram, det_pull, J, pencil_det, one_mul]

/-- A symmetric determinant-one matrix with vanishing
first two entries of row zero, vanishing `(1,2)` entry and opposite `(0,2)`
and `(1,1)` entries belongs to the pencil. -/
theorem eq_pencil {A : M3} (hs : A.IsSymm) (hd : A.det = 1)
    (h₁ : A 0 0 = 0) (h₂ : A 0 1 = 0) (h₃ : A 0 2 + A 1 1 = 0) (h₄ : A 1 2 = 0) :
    A = pencil (A 2 2) := by
  have ha : A 1 1 = -A 0 2 := by linarith
  rw [Matrix.det_fin_three, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2, h₁, h₂, h₄, ha] at hd
  have hc : A 0 2 = 1 := by
    have hpos : 0 < A 0 2 ^ 2 + A 0 2 + 1 := by nlinarith [sq_nonneg (A 0 2 + 1 / 2)]
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (A 0 2 - 1) * (A 0 2 ^ 2 + A 0 2 + 1) = 0
      by linear_combination hd)).resolve_right hpos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2, h₁, h₂, h₄, ha, hc]

end MathlibExt.Dynamics.IndefiniteValues
