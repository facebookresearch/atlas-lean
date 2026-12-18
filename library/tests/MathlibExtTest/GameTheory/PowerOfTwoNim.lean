/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PowerOfTwoNim
import Mathlib.Tactic

open MathlibExt.GameTheory.PowerOfTwoNim MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.PowerOfTwoNim

-- The heap xor is twelve: its low-bit weight is four, not the bit index two.
private abbrev heaps := [23, 11, 16]
example : nimSum heaps = 12 ∧ smallest (nimSum heaps) = 4 := by decide
example : IsP (game true (heaps, 3)) (heaps, 3) ∧ ¬ IsP (game true (heaps, 4)) (heaps, 4) := by
  exact ⟨(isP_finite_iff heaps 3).mpr (by decide), mt (isP_finite_iff heaps 4).mp (by decide)⟩

-- Removing four leaves xor eight. This is a winning opening in the capped game but
-- does not leave a losing position under ordinary Nim rules.
private abbrev afterFour := [19, 11, 16]
example : (afterFour, 4) ∈ moves true (heaps, ⊤) ∧
    IsP (game true (afterFour, 4)) (afterFour, 4) ∧
    ¬ IsP (game false (afterFour, ⊤)) (afterFour, ⊤) := by
  refine ⟨by decide, (isP_finite_iff _ 4).mpr (by decide), ?_⟩
  exact fun h => (by decide : nimSum afterFour ≠ 0)
    ((unrestricted_outcome _).1.mp ((unrestricted_outcome _).2.mpr h))

-- The global cap is neither doubled nor confined to the heap just used. Removal of three
-- (not a power of two) is allowed from a different heap, but removal of five is not.
example : ([19, 8, 16], 3) ∈ moves true (afterFour, 4) ∧
    ([19, 6, 16], 5) ∉ moves true (afterFour, 4) := by decide

-- Zero xor with an unrestricted opening is losing without asserting infinity < infinity.
example : IsP (game true ([0, 14, 9, 7], ⊤)) ([0, 14, 9, 7], ⊤) :=
  (unrestricted_outcome _).1.mpr (by decide)
example : moves true (heaps, 0) = ∅ ∧ moves true ([], ⊤) = ∅ ∧ smallest 0 = ⊤ := by decide

#print axioms MathlibExt.GameTheory.PowerOfTwoNim.isP_finite_iff
#print axioms MathlibExt.GameTheory.PowerOfTwoNim.unrestricted_outcome

end MathlibExtTest.GameTheory.PowerOfTwoNim
