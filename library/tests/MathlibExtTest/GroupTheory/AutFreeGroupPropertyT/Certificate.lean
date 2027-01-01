/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GroupTheory.AutFreeGroupPropertyT.Certificate

/-! Tests for the checks of the certificate: table entries and coefficient trees, on correct and on
altered input. -/

namespace MathlibExtTest.GroupTheory.AutFreeGroupPropertyT.Certificate

open MathlibExt.GroupTheory.AutFreeGroupPropertyT

-- A table entry is accepted for its own product and rejected for another class or product.
example : ent 0 0 21 (item ssT 0) = true ∧ ent 0 0 21 0 = false ∧
    ent 0 0 9 (item ssT 0) = false := by decide +kernel

-- Two points are covered only when their kinds have a table and their indices lie inside it.
example : valid (0, 3, 0) (0, 5, 0) = true ∧ valid (0, 5, 0) (0, 3, 0) = false ∧
    valid (0, 3, 0) (0, 21, 0) = false ∧ valid (1, 0, 0) (4, 0, 0) = false := by decide +kernel

-- The final check needs non-negative coefficients with the right sum.
example : closed 3 (.node (.leaf 1) (.leaf 2)) = true ∧
    closed 4 (.node (.leaf 1) (.leaf 2)) = false ∧
    closed 3 (.node (.leaf 4) (.leaf (-1))) = false := by decide +kernel

-- A block with one vector adds the square of its row entry, here `(-3) ^ 2`, to the class of `1`.
example : quad [(0, 0, 5)] (zeroT 8) (closed 9) = true ∧
    quad [(0, 0, 5)] (zeroT 8) (closed 8) = false := by decide +kernel

end MathlibExtTest.GroupTheory.AutFreeGroupPropertyT.Certificate
