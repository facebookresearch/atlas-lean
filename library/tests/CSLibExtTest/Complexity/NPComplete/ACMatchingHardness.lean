/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ACMatchingHardness

namespace MetaMathlibExt.Complexity.NPComplete.ACMatching

open BitstringEncoding Hardness

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec acMatchingDec :=
  satDec_polyManyOneRed_acMatching

-- Both lists terminate in a constant even when there are no variables.
example : ofEdges 0 [] = (ar, [0], 0, [(1, 2)], [(1, 2)]) := rfl

example : acMatchingDec (bitEncode (ofEdges 0 [])) = true := by
  rw [ofEdges_iff (by simp)]
  exact ⟨fun _ => 0, by simp [Cslib.Complexity.Karp.ColProper]⟩

-- Parallel edges reuse their endpoints, but their third variables are fresh.
example : patternTokens 2 [(0, 1), (0, 1)] =
    [(1, 1), (1, 0), (0, 0), (1, 0), (0, 2), (0, 1),
     (1, 1), (1, 0), (0, 0), (1, 0), (0, 5), (0, 1), (1, 2)] := rfl

example : acMatchingDec (bitEncode (ofEdges 2 [(0, 1), (0, 1)])) = true := by
  rw [ofEdges_iff (by simp)]
  refine ⟨fun i => if i = 0 then 0 else 1, ?_⟩
  simp [Cslib.Complexity.Karp.ColProper]

-- Even after a satisfiable row, a loop forces a repeated colour in its row.
example : acMatchingDec (bitEncode (ofEdges 2 [(0, 1), (1, 1)])) = false := by
  rw [Bool.eq_false_iff, Ne, ofEdges_iff (by simp)]
  rintro ⟨f, hf⟩
  exact hf (1, 1) (by simp) rfl

end MetaMathlibExt.Complexity.NPComplete.ACMatching
