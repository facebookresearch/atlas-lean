/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GreenHackenbushTreeValue

namespace MathlibExtTest.GameTheory.GreenHackenbushTreeValue

open MathlibExt.GameTheory.GreenHackenbush Forest
open MetaMathlibExt.SpragueGrundy

-- Two leaves on a shared trunk: the trunk cut removes all three edges, whereas cutting either
-- leaf leaves the same two-edge stalk. There is no cut leaving only the trunk.
private def fork : Forest := branch (tuft [1, 1]) bare

example : fork.cuts = {bare, stalk 2} ∧ fork.edges = 3 ∧ fork.value = 1 := by decide

-- The second cut option has value 2, greater than the starting value. The correct rule is
-- mex, not one plus the maximum option value.
example : stalk 2 ∈ fork.cuts ∧ fork.value < (stalk 2).value ∧
    MetaMathlibExt.SpragueGrundy.Equiv fork.game (nimHeap 1) :=
  ⟨by decide, by decide, equiv_nimHeap_value fork⟩

-- At an interior attachment the lengths 1 and 2 combine to 3; their supporting edge then
-- adds one. Neither the game-equivalence conclusion nor the subtree cut assumes a graph fusion.
example : let C : Context := .above .hole bare
    MetaMathlibExt.SpragueGrundy.Equiv (C.fill (tuft [1, 2])).game (stalk 4).game :=
  equiv_replace_tuft (.above .hole bare) [1, 2]

example : (tuft [0, 1, 1]).value = 0 ∧ (stalk 0).cuts = ∅ := by decide

end MathlibExtTest.GameTheory.GreenHackenbushTreeValue
