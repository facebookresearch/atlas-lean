/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RainbowConnectionTwoHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# Boundary cases for the reduction to two-color rainbow connectivity
-/

namespace CSLibExtTest.Complexity.NPComplete.RainbowConnectionTwoHardness

open MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo
open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec rainbowConnectionTwoDec :=
  satDec_polyManyOneRed_rainbowConnectionTwo

-- The empty source graph is 3-colorable, even though a target with no vertices is invalid.
example : rainbowConnectionTwoDec (reduce (encodeE 0 [])) = true := by
  rw [← correct (by simp), col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper (by simp)]
  exact ⟨by simp, fun _ => 0, by simp [ColProper]⟩

-- The graph used on undecodable inputs is complete, but not 3-colorable.
example : rainbowConnectionTwoDec (reduce noCol) = false := by
  rw [noCol, ← correct (by decide)]
  exact col3Dec_noCol

-- No two terminals are adjacent. The length of an encoded graph is positive even for n = 0.
example (n : ℕ) (es E : List (ℕ × ℕ)) :
    ∃ a b : Fin (target (bound (encodeE n es)) E).1,
      a ≠ b ∧ ¬(Graph (target (bound (encodeE n es)) E)).Adj a b := by
  have hr : 1 ≤ bound (encodeE n es) := by simp [bound, encodeE_eq]; omega
  have h := hub_lt (bound (encodeE n es))
  refine ⟨⟨0, by change 0 < order _; omega⟩, ⟨1, by change 1 < order _; omega⟩, ?_, ?_⟩
  · exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
  · intro he
    exact hr.not_gt (ordered (by exact Nat.zero_le _) he).1

end CSLibExtTest.Complexity.NPComplete.RainbowConnectionTwoHardness
