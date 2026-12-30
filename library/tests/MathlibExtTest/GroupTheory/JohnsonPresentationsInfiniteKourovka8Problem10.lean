/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.JohnsonPresentationsInfiniteKourovka8Problem10

open MathlibExt.GroupTheory.JohnsonPresentationsInfiniteKourovka8Problem10Wanted

-- Check the result against the two relators without unfolding the proof's permutation action.
example :
    let a := FreeGroup.of (0 : Fin 2)
    let b := FreeGroup.of (1 : Fin 2)
    Infinite (PresentedGroup {a ^ 15, a * b * (b ^ 3 * a ^ 3)⁻¹}) :=
  johnsonGroupFifteenInfinite_holds
