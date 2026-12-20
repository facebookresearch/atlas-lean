/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanMemNP

/-!
# Tests for the unit open-shop verifier

Exercise the raw certificate checks as well as the public membership result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance)

example : unitOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP :=
  unitOpenShopPrecedenceMakespan_mem_NP

-- No operation needs a time, despite the large machine count.
example : verify (bitEncode ((1024, [], [], 0) : UnitFlowShopPrecedenceMakespanInstance), []) =
    true := by decide

private def jobs (arcs : List (ℕ × ℕ)) :=
  bitEncode ((2, [[1, 1], [1, 1]], arcs, 4) : UnitFlowShopPrecedenceMakespanInstance)

-- Simultaneous starts are allowed exactly when neither machine nor job is shared.
private def swapTimes := certificate (fun k j : Fin 2 => (k.val + j.val) % 2)

example : verify (jobs [], swapTimes) = true := by decide
example : verify (jobs [(0, 1)], swapTimes) = false := by decide
example : verify (jobs [], certificate (fun k _ : Fin 2 => k.val)) = false := by decide
example : verify (jobs [], certificate (fun _ j : Fin 2 => j.val)) = false := by decide

-- Finishing the first job before the second suffices for a forward arc, but not a cycle.
private def serial := certificate (fun k j : Fin 2 => 2 * j.val + k.val)

example : verify (jobs [(0, 1)], serial) = true := by decide
example : verify (jobs [(0, 1), (1, 0)], serial) = false := by decide
example : verify (jobs [(0, 2)], serial) = false := by decide

-- Duplicate or out-of-range position tags cannot hide a collision.
example : numbered (bitEncode ([(0, 1), (0, 2)] : List (ℕ × ℕ))) = false := by decide
example : numbered (bitEncode ([(0, 1), (2, 2)] : List (ℕ × ℕ))) = false := by decide
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
