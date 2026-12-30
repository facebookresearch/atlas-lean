/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.LastBlocks

open MathlibExt.GroupTheory.TwoClosedSL MulAction Matrix Subgroup
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)

-- Even in the order-39 case, points with stabilizer of order prime to thirteen admit no shift.
example {Ω : Type} [MulAction S Ω] {x y : Ω} (hx : Nat.card (stabilizer S x) = 39)
    (hy : ¬13 ∣ Nat.card (stabilizer S y)) : coupling S x y = stabilizer S y := by
  have h := coupling_cases (x := x) (.inr (.inr (.inr (.inr hx)))) y
  exact le_antisymm (relIndex_eq_one.mp (h.resolve_right fun e => hy e.2.1))
    (stabilizer_le_coupling S x y)
