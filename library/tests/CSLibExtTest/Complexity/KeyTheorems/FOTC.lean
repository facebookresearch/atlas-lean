/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC

namespace MetaMathlibExt.Complexity.KeyTheorems.FOTC

open Cslib.Complexity.Classes

-- Forward use (`tcDefinable → tcEncodings ∈ NL`): ordered graphs with a directed path from `0`
-- to `n - 1` (and accepting the empty graph `n = 0`).
private def minToMaxPath : TCFO :=
  .exists (.exists (.and (.not (.exists (.rel 0 [0, 2])))
    (.and (.not (.exists (.rel 0 [1, 0])))
      (.tc (.rel 1 [0, 1]) [1] [0]))))

example : tcEncodings {G : TCOrderedGraph |
    G.2.length = G.1 * G.1 ∧
    if h : 0 < G.1 then tcSat G h minToMaxPath else True} ∈ NL := by
  rw [fo_tc_eq_nl]
  refine ⟨minToMaxPath, true, fun G hG => ?_⟩
  simp [hG]

-- Reverse use (`tcEncodings ∈ NL → tcDefinable`): any class whose encodings are in `NL` is
-- `FO + TC`-definable via `fo_tc_eq_nl`.
example (K : Set TCOrderedGraph) (h : tcEncodings K ∈ NL) : tcDefinable K :=
  (fo_tc_eq_nl K).mp h

end MetaMathlibExt.Complexity.KeyTheorems.FOTC
