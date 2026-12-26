/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.QuarticTagDetector
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Ring

/-!
# Two commutator shapes in the binary unitriangular group

Use coordinates on the four superdiagonals of a five by five matrix with
diagonal entries one. The fourth power and two weight-four commutators
are supported in the upper right corner. Their entries depend only on
the first superdiagonal.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open scoped commutatorElement

/-- The upper triangular entries of a binary unitriangular matrix of size five. -/
@[ext] structure Upper where
  /-- First superdiagonal. -/
  first : Block
  /-- Entry in position (1,3). -/
  e : K
  /-- Entry in position (2,4). -/
  f : K
  /-- Entry in position (3,5). -/
  g : K
  /-- Entry in position (1,4). -/
  h : K
  /-- Entry in position (2,5). -/
  i : K
  /-- Entry in position (1,5). -/
  j : K

instance : Finite Upper := Finite.of_injective
  (fun x : Upper => (x.first, x.e, x.f, x.g, x.h, x.i, x.j)) (by
    rintro ⟨⟩ ⟨⟩; simp)

namespace Upper

instance : One Upper := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Mul Upper := ⟨fun x y =>
  ⟨x.first + y.first,
    x.e + y.e + x.first 0 * y.first 1,
    x.f + y.f + x.first 1 * y.first 2,
    x.g + y.g + x.first 2 * y.first 3,
    x.h + y.h + x.first 0 * y.f + x.e * y.first 2,
    x.i + y.i + x.first 1 * y.g + x.f * y.first 3,
    x.j + y.j + x.first 0 * y.i + x.e * y.g + x.h * y.first 3⟩⟩

private theorem one_def : (1 : Upper) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl

private theorem mul_def (x y : Upper) : x * y =
  ⟨x.first + y.first,
    x.e + y.e + x.first 0 * y.first 1,
    x.f + y.f + x.first 1 * y.first 2,
    x.g + y.g + x.first 2 * y.first 3,
    x.h + y.h + x.first 0 * y.f + x.e * y.first 2,
    x.i + y.i + x.first 1 * y.g + x.f * y.first 3,
    x.j + y.j + x.first 0 * y.i + x.e * y.g + x.h * y.first 3⟩ := rfl

instance : Monoid Upper where
  mul_assoc x y z := by
    apply Upper.ext <;> simp [mul_def, add_assoc] <;> ring
  one_mul x := by apply Upper.ext <;> simp [mul_def, one_def]
  mul_one x := by apply Upper.ext <;> simp [mul_def, one_def]

/-- The matrix with just one possible off-diagonal entry in the top right corner. -/
def corner (a : K) : Upper := ⟨0, 0, 0, 0, 0, 0, a⟩

/-- Products add first superdiagonals. -/
theorem first_mul (x y : Upper) : (x * y).first = x.first + y.first := rfl

/-- Multiplying two corner matrices adds their top-right entries. -/
theorem corner_add (a b : K) : corner (a + b) = corner a * corner b := by
  apply Upper.ext <;> simp [corner, mul_def]

/-- Corner matrices commute with every upper unitriangular matrix. -/
theorem corner_commute (a : K) (x : Upper) : Commute (corner a) x := by
  apply Upper.ext <;> simp [corner, mul_def, add_comm]

private theorem square (x : Upper) : x * x =
    ⟨0, x.first 0 * x.first 1, x.first 1 * x.first 2, x.first 2 * x.first 3,
      x.first 0 * x.f + x.e * x.first 2, x.first 1 * x.g + x.f * x.first 3,
      x.first 0 * x.i + x.e * x.g + x.h * x.first 3⟩ := by
  apply Upper.ext <;> simp [mul_def, ZModModule.add_self]

/-- The fourth power is the corner matrix of the product of the first superdiagonal. -/
theorem fourth_power (x : Upper) :
    x ^ 4 = corner (x.first 0 * x.first 1 * x.first 2 * x.first 3) := by
  rw [pow_add x 2 2, sq, square x, square]
  apply Upper.ext <;> simp [corner, mul_assoc]

/-- Every binary unitriangular matrix of size five has eighth power one. -/
theorem eighth (x : Upper) : x ^ 8 = 1 := by
  rw [show 8 = 4 + 4 by rfl, pow_add, fourth_power, ← corner_add, CharTwo.add_self_eq_zero]
  rfl

instance : Group Upper where
  inv x := x ^ 7
  inv_mul_cancel x := by change x ^ 7 * x = 1; rw [← pow_succ]; exact eighth x

private theorem bracket_mul (x y : Upper) : ⁅x, y⁆ * (y * x) = x * y := by
  simp [commutatorElement_def, mul_assoc]

private theorem leading {p a b c d : K} (h : p + (b + a + d) = a + b + c) :
    p = c + d := by grind

private theorem bracket (x y : Upper) :
    ∃ h i j, ⁅x, y⁆ = ⟨0,
      x.first 0 * y.first 1 + y.first 0 * x.first 1,
      x.first 1 * y.first 2 + y.first 1 * x.first 2,
      x.first 2 * y.first 3 + y.first 2 * x.first 3, h, i, j⟩ := by
  have he := bracket_mul x y
  have h₁ : ⁅x, y⁆.first = 0 := by
    have h := congrArg first he
    rw [first_mul, first_mul, first_mul, add_comm y.first] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  refine ⟨⁅x, y⁆.h, ⁅x, y⁆.i, ⁅x, y⁆.j, Upper.ext h₁ ?_ ?_ ?_ rfl rfl rfl⟩
  · have h := congrArg e he
    simp only [mul_def, h₁, Pi.zero_apply, zero_mul, add_zero] at h
    exact leading h
  · have h := congrArg f he
    simp only [mul_def, h₁, Pi.zero_apply, zero_mul, add_zero] at h
    exact leading h
  · have h := congrArg g he
    simp only [mul_def, h₁, Pi.zero_apply, zero_mul, add_zero] at h
    exact leading h


private theorem next_bracket (x : Upper) (a b c d r s : K) :
    ∃ j, ⁅x, (⟨0, a, b, c, d, r, s⟩ : Upper)⁆ =
      ⟨0, 0, 0, 0, x.first 0 * b + a * x.first 2, x.first 1 * c + b * x.first 3, j⟩ := by
  let y : Upper := ⟨0, a, b, c, d, r, s⟩
  obtain ⟨u, v, j, he⟩ := bracket x y
  have eq := bracket_mul x y
  rw [he] at eq
  simp only [y, Pi.zero_apply, zero_mul, mul_zero, add_zero] at he
  rw [he]
  have eu := congrArg h eq
  have ev := congrArg i eq
  simp only [mul_def, y, Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add] at eu ev
  exact ⟨j, Upper.ext rfl rfl rfl rfl (by grind) (by grind) rfl⟩

/-- Read one position of the first superdiagonal across four matrices. -/
def column (x y z w : Upper) (p : Fin 4) : Block :=
  ![x.first p, y.first p, z.first p, w.first p]

/-- A right-nested bracket of four matrices is the corner matrix of
the nested quartic evaluated on the four columns of first entries. -/
theorem nested_bracket (x y z w : Upper) :
    ⁅x, ⁅y, ⁅z, w⁆⁆⁆ =
      let c := column x y z w
      corner (nested (c 0) (c 1) (c 2) (c 3)) := by
  obtain ⟨p, q, r, he⟩ := bracket z w
  rw [he]
  obtain ⟨j, hj⟩ := next_bracket y _ _ _ p q r
  rw [hj]
  apply mul_right_cancel
  rw [bracket_mul]
  apply Upper.ext <;> simp [mul_def, corner, nested, triple, minor, column] <;> grind

/-- Bracketing two brackets gives the corner matrix of the paired
quartic evaluated on the four columns of first entries. -/
theorem paired_bracket (x y z w : Upper) :
    ⁅⁅x, y⁆, ⁅z, w⁆⁆ =
      let c := column x y z w
      corner (paired (c 0) (c 1) (c 2) (c 3)) := by
  obtain ⟨p, q, r, he⟩ := bracket z w
  obtain ⟨a, b, c, hf⟩ := bracket x y
  rw [he, hf]
  apply mul_right_cancel
  rw [bracket_mul]
  apply Upper.ext <;> simp [mul_def, corner, paired, minor, column] <;> grind

end Upper

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
