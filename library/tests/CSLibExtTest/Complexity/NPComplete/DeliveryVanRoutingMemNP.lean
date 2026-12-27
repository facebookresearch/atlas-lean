/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DeliveryVanRoutingMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting

open BitstringEncoding

example : deliveryVanRoutingDec ∈ Cslib.Complexity.NP := deliveryVanRouting_mem_NP

private def outArc : Arc := (0, 1, 1, 3)
private def backArc : Arc := (1, 0, 2, 0)

private def accepts (s : ℕ) (arcs : List Arc) (rs : List Row) : Bool :=
  verify (bitEncode ((2, arcs, s) : DeliveryVanRoutingInstance), bitEncode rs)

-- The route need not be in input order. The prefix weights are -2 and 0.
example : accepts 0 [backArc, outArc] [(outArc, 1, 1, 3), (backArc, 2, 3, 3)] = true := by
  decide +kernel

-- Reversing the cycle and changing the start preserves the total but not the prefix test.
example : accepts 1 [backArc, outArc] [(backArc, 1, 2, 0), (outArc, 2, 3, 3)] = false := by
  decide +kernel

-- A forged running total cannot create extra slack.
example : accepts 0 [outArc, backArc] [(outArc, 1, 1, 4), (backArc, 2, 3, 4)] = false := by
  decide +kernel

-- Even a walk with the correct weights must return to the start.
example : accepts 0 [outArc] [(outArc, 1, 1, 3)] = false := by decide +kernel

-- Repeating a balanced cycle violates uniqueness of the endpoint pairs.
example : accepts 0 [outArc, backArc, outArc, backArc]
    (label (start 0) [outArc, backArc, outArc, backArc]) = false := by decide +kernel

example : accepts 0 [] [] = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel
example : verify (bitEncode ((2, [outArc, backArc], 0) : DeliveryVanRoutingInstance), [true]) =
    false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting
