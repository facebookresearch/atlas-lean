/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeMemNP

/-!
# Tests for the deadline-three scheduling verifier

Exercise the raw certificate format, the capacity check and the distinction between an increasing
edge list and a strict partial order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance)
open MetaMathlibExt.BitstringEncoding

example : precedenceConstrainedSchedulingDeadlineThreeDec ∈ Cslib.Complexity.NP :=
  precedenceConstrainedSchedulingDeadlineThree_mem_NP

private def accepts (i : PrecedenceConstrainedSchedulingInstance) (u : List Bool)
    (slots : List (List Bool)) : Bool :=
  verify (bitEncode i, delimit u ++ (slots.map delimit).flatten)

-- Three successive tasks fill all three slots on one processor.
example : accepts ([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) [true] [[], [true], [false]] =
    true := by decide

-- The order is missing its transitive edge, despite the increasing start times.
example : accepts ([1, 1, 1], 1, [(0, 1), (1, 2)], 3) [true] [[], [true], [false]] = false := by
  decide

-- Neither an inflated counter nor a second spelling of slot two can hide a collision.
example : accepts ([1, 1], 1, [], 3) [true] [[false], [false]] = false := by decide
example : accepts ([1, 1], 1, [], 3) [true, true] [[], []] = false := by decide
example : accepts ([1, 1], 1, [], 3) [true] [[false], [false, true]] = false := by decide

-- A large processor count needs no unary expansion, including for the empty schedule.
example : accepts ([1, 1], 1024, [], 3) [] [[], []] = true := by decide
example : accepts ([], 1, [], 3) [] [] = true := by decide
example : accepts ([1], 1, [(0, 1)], 3) [] [[]] = false := by decide
example : accepts ([1], 1, [], 2) [] [[]] = false := by decide
example : verify ([true], [false]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
