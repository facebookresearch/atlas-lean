/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import Mathlib.Algebra.Group.End

/-!
# Diagonal conjugation of elementary matrices

A family of coefficient units defines a diagonal unit in finite `GL`. Conjugation by this
unit acts on the `(i, j)` elementary root by left multiplication by `d i` and right
multiplication by `(d j)⁻¹`. In particular it preserves the elementary subgroup as a subgroup.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*}

/-- The diagonal matrix of a family of units, with the diagonal of their inverses as inverse. -/
def diagonalOfUnits [Semiring R] (d : n → Rˣ) : GL n R where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => (↑((d i)⁻¹) : R)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.mul_inv, Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp only [Units.inv_mul, Matrix.diagonal_one]

/-- The underlying matrix of `diagonalOfUnits d` has diagonal entries `(d i : R)`. -/
@[simp]
lemma coe_diagonalOfUnits [Semiring R] (d : n → Rˣ) :
    (↑(diagonalOfUnits d) : Matrix n n R) = Matrix.diagonal fun i => (d i : R) := rfl

/-- The underlying matrix of `(diagonalOfUnits d)⁻¹` has diagonal entries `↑((d i)⁻¹)`. -/
@[simp]
lemma coe_diagonalOfUnits_inv [Semiring R] (d : n → Rˣ) :
    (↑((diagonalOfUnits d)⁻¹) : Matrix n n R) =
      Matrix.diagonal fun i => (↑((d i)⁻¹) : R) := rfl

variable [Ring R]

/-- Conjugation by a diagonal unit rescales a transvection on its two sides in the given order. -/
lemma diagonalOfUnits_mul_elementary_mul_inv (d : n → Rˣ) (i j : n) (hij : i ≠ j) (a : R) :
    diagonalOfUnits d * elementary i j hij a * (diagonalOfUnits d)⁻¹ =
      elementary i j hij ((d i : R) * a * ↑((d j)⁻¹)) := by
  apply Units.ext
  simp only [Units.val_mul, coe_diagonalOfUnits, coe_diagonalOfUnits_inv, coe_elementary]
  rw [mul_add, mul_one, add_mul, Matrix.diagonal_mul_diagonal]
  simp only [Units.mul_inv, Matrix.diagonal_one]
  congr 1
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.single_apply]
  by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]

/-- The image of the elementary subgroup under conjugation by a diagonal unit is itself. -/
lemma elementarySubgroup_map_conj_diagonalOfUnits (d : n → Rˣ) :
    (elementarySubgroup n R).map (MulAut.conj (diagonalOfUnits d)).toMonoidHom =
      elementarySubgroup n R := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, elementarySubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    change MulAut.conj (diagonalOfUnits d) (elementary i j hij a) ∈ elementarySubgroup n R
    rw [MulAut.conj_apply, diagonalOfUnits_mul_elementary_mul_inv]
    exact elementary_mem_elementarySubgroup i j hij _
  · rw [show elementarySubgroup n R = Subgroup.closure (elementarySet n R) from rfl,
      Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    refine Subgroup.mem_map.mpr ⟨elementary i j hij (↑((d i)⁻¹) * a * ↑(d j)),
      elementary_mem_elementarySubgroup i j hij _, ?_⟩
    change MulAut.conj (diagonalOfUnits d) _ = _
    rw [MulAut.conj_apply, diagonalOfUnits_mul_elementary_mul_inv,
      ← mul_assoc (d i : R) (↑((d i)⁻¹) * a) (d j : R), Units.mul_inv_cancel_left,
      Units.mul_inv_cancel_right]

end Matrix.GeneralLinearGroup
