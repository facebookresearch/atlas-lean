/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace Matrix.SpecialLinearGroup

/-- Over a field `F` and in degree `n ≥ 2`, a matrix in the special linear group is central
if and only if it is a scalar matrix whose scalar has `n`-th power equal to one.
Mathlib's `mem_center_iff` holds over any commutative ring and needs no degree bound. -/
public theorem mem_center_iff_exists_scalar_of_field {F : Type*} [Field F] {n : ℕ}
    (_hn : 2 ≤ n) {A : SpecialLinearGroup (Fin n) F} :
    A ∈ Subgroup.center (SpecialLinearGroup (Fin n) F) ↔
      ∃ r : F, r ^ n = 1 ∧ (A : Matrix (Fin n) (Fin n) F) = scalar (Fin n) r := by
  simpa only [Fintype.card_fin, eq_comm] using (mem_center_iff (A := A))

end Matrix.SpecialLinearGroup
