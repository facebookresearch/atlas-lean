/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaxDirectedCutHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-! # Tests for the SAT reduction to MAX DIRECTED CUT -/

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec maxDirectedCutDec :=
  satDec_polyManyOneRed_maxDirectedCut

-- The padding triangle ensures a positive threshold on an empty graph.
example : target 0 [] = (3, [(0, 1), (1, 2), (2, 0)], 1) := rfl

-- Repeating a constraint allocates new auxiliary vertices, not repeated arcs.
example : WellFormed (target 2 [(0, 1), (0, 1)]) := target_good (by decide)

example : maxDirectedCutDec (bitEncode (target 2 [(0, 1), (0, 1)])) = true := by
  rw [← target_correct (by decide), col3Dec_encodeE_eq_true]
  refine ⟨by decide, (colorable_iff_exists_colProper (by decide)).mpr ?_⟩
  exact ⟨fun v => if v = 0 then 0 else 1, by unfold ColProper; decide⟩

-- The four-clique used by `reduceCol` on malformed SAT input stays a no-instance.
example : maxDirectedCutDec (bitEncode (target 4
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [← target_correct (by decide)]
  exact col3Dec_noCol

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
