/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DomaticNumberCircularArcMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc

example : domaticNumberCircularArcDec ∈ Cslib.Complexity.NP := domaticNumberCircularArc_mem_NP

-- An exponentially large independent set needs no rows.
example : Valid (2 ^ 60) [] 1 0 0 [] [] [] := by
  simp [Valid, ← simple_iff, GraphColoring.Verification.ok, GraphColoring.Verification.recs,
    GraphColoring.Verification.allPairs]

-- Two adjacent vertices of different colours, with one wrapping arc and one singleton.
example : Valid 2 [(1, 0)] 2 3 0 (spokes 2) (spokes 2)
    [((0, 0), 2, 0), ((1, 1), 0, 0)] := by
  simp [Valid, Star, ← simple_iff, Seen, Link, Hit, CircularArcColoring.OnArc,
    show spokes 2 = [(0, 2), (1, 2)] from rfl, List.mem_cons]
  decide

-- A sparse certificate cannot insert the omitted vertex into an occupied gap.
example : ¬ Valid 3 [(0, 1)] 1 0 0 [] [] [((0, 0), 2, 0), ((1, 0), 0, 1)] := by
  rintro ⟨-, -, -, -, -, -, (⟨-, h⟩ | ⟨hv, -⟩)⟩
  · exact h _ List.mem_cons_self (by simp [CircularArcColoring.OnArc])
  · exact absurd hv.2.1 (by decide)

-- Repeating a colour cannot disguise the lack of a second dominating block.
example : ¬ Valid 2 [(0, 1)] 2 3 0 (spokes 2) [(0, 2), (0, 2)]
    [((0, 0), 0, 0), ((1, 0), 0, 0)] := by
  rintro ⟨-, -, -, -, -, -, (⟨h, -⟩ | ⟨-, hj, -⟩)⟩
  · exact absurd h (by decide)
  · exact absurd (star_mem hj (j := 1) (by decide)) (by decide)

end MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc
