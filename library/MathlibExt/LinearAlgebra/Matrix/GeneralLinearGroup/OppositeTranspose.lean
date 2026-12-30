/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
public import Mathlib.Algebra.Group.Units.Opposite

/-! # Opposite coefficients and elementary general linear groups -/

public section

open MulOpposite

namespace Matrix.GeneralLinearGroup

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n] {R : Type v}

/-- Opposite transpose is a group equivalence from the opposite of `GL n R` to
`GL n Rᵐᵒᵖ`, obtained from the matrix equivalence `RingEquiv.mopMatrix`. -/
def opTransposeMulEquiv [Semiring R] : (GL n R)ᵐᵒᵖ ≃* GL n Rᵐᵒᵖ :=
  Units.opEquiv.symm.trans (Units.mapEquiv
    (RingEquiv.mopMatrix : Matrix n n Rᵐᵒᵖ ≃+* (Matrix n n R)ᵐᵒᵖ).symm.toMulEquiv)

/-- The equivalence transposes the entries and takes their opposites. -/
@[simp]
theorem opTransposeMulEquiv_apply_entry [Semiring R] (g : (GL n R)ᵐᵒᵖ) (i j : n) :
    (opTransposeMulEquiv g).val i j = op (g.unop.val j i) := by
  rfl

/-- Opposite transpose interchanges the two indices of an elementary generator and
sends its coefficient to the opposite ring. -/
@[simp]
theorem opTransposeMulEquiv_elementary [Ring R] (i j : n) (hij : i ≠ j) (a : R) :
    opTransposeMulEquiv (op (elementary i j hij a)) = elementary j i hij.symm (op a) := by
  apply Units.ext
  ext row col
  rw [opTransposeMulEquiv_apply_entry]
  change op ((1 + Matrix.single i j a) col row) =
    (1 + Matrix.single j i (op a)) row col
  have hOne : op ((1 : Matrix n n R) col row) = (1 : Matrix n n Rᵐᵒᵖ) row col := by
    by_cases h : row = col
    · subst col
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      rfl
    · rw [Matrix.one_apply_ne (Ne.symm h), Matrix.one_apply_ne h]
      rfl
  have hSingle : op (Matrix.single i j a col row) = Matrix.single j i (op a) row col := by
    simp only [Matrix.single_apply]
    by_cases h : i = col ∧ j = row
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩)]
      rfl
  simp only [Matrix.add_apply, op_add, hOne, hSingle]

/-- Opposite transpose carries the opposite of the elementary subgroup onto the
actual elementary subgroup over the opposite coefficient ring. -/
theorem elementarySubgroup_op_map_opTransposeMulEquiv (n : Type u) [Fintype n] [DecidableEq n]
    (R : Type v) [Ring R] :
    (elementarySubgroup n R).op.map opTransposeMulEquiv.toMonoidHom =
      elementarySubgroup n Rᵐᵒᵖ := by
  rw [elementarySubgroup, Subgroup.op_closure, MonoidHom.map_closure, elementarySubgroup]
  congr 1
  ext g
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu with ⟨i, j, hij, a, h⟩
    have hu' : u = op (elementary i j hij a) := unop_injective h
    refine ⟨j, i, hij.symm, op a, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, hu', opTransposeMulEquiv_elementary]
  · rintro ⟨i, j, hij, a, rfl⟩
    refine ⟨op (elementary j i hij.symm a.unop), ⟨j, i, hij.symm, a.unop, rfl⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, opTransposeMulEquiv_elementary]
    rfl

end Matrix.GeneralLinearGroup
