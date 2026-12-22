/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsMemNP

/-! # Sparse certificates for domination in split graphs -/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

example : dominatingSetSplitGraphsDec ∈ Cslib.Complexity.NP := dominatingSetSplitGraphs_mem_NP

-- The two leaves point to the centre. Vertex 3 is isolated and costs one more unit.
private def star : Certificate :=
  ([0], [(1, 0), (2, 0)], 2, [(0, 1), (2, 0)], [(1, 0), (2, 0)])

example : verify (bitEncode (4, [(0, 1), (2, 0)], 2), bitEncode star) = true := by decide

example : verify (bitEncode (4, [(0, 1), (2, 0)], 1), bitEncode star) = false := by decide

-- Two distinct arcs with the same source cannot account for two dominated vertices.
example : verify (bitEncode (3, [(0, 1), (0, 2)], 1),
    bitEncode (([0], [(0, 1), (0, 2)], 2, [(0, 1), (0, 2)], [(0, 1), (0, 2)]) : Certificate)) =
    false := by decide

-- The listed vertices meet every edge but do not form a clique.
example : verify (bitEncode (3, [(0, 1), (2, 0)], 1),
    bitEncode (([1, 2], star.2) : Certificate)) = false := by decide

-- No edges: at the full budget the same empty lists work for every positive vertex count.
example (n : ℕ) (hn : 0 < n) : verify (bitEncode (n, ([] : List (ℕ × ℕ)), n),
    bitEncode (([], [], 0, [], []) : Certificate)) = true := by
  apply (verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)).mpr
  simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.ok,
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.recs,
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.allPairs,
    StructureOK, hn, hn.ne']

-- An arc ending at another source does not certify domination by a selected vertex.
example : verify (bitEncode (3, [(0, 1), (1, 2)], 1),
    bitEncode (([1], [(0, 1), (1, 2)], 2, [(0, 1), (1, 2)], [(0, 1), (1, 2)]) : Certificate)) =
    false := by decide

-- A reversed duplicate invalidates even a graph whose budget covers every vertex.
example : verify (bitEncode (2, [(0, 1), (1, 0)], 2),
    bitEncode (([0], [], 0, [(0, 1), (1, 0)], []) : Certificate)) = false := by decide

example : verify ([true], bitEncode star) = false := by decide

end CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsMemNP
