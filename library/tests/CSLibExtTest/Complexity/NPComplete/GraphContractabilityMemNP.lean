/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphContractabilityMemNP

/-! # Sparse certificates for GRAPH CONTRACTABILITY -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

-- No rows are needed for isolated vertices, including when there are no vertices at all.
example (n : ℕ) : check (n, [], n, []) (0, [], []) := by
  simp [check, WellFormed, rowsOk, edgesOk]

-- Contract one edge, leaving an arbitrary number of isolated vertices implicit.
example (n : ℕ) : check (n + 2, [(1, 0)], n + 1, []) (1, [1], [(0, 0, 0), (1, 0, 1)]) := by
  simp [check, WellFormed, rowsOk, edgesOk, linked]

-- Equal depths cannot certify a parent, even for adjacent vertices with the same image.
example : ¬check (2, [(1, 0)], 1, []) (1, [1], [(0, 0, 0), (1, 0, 0)]) := by
  simp [check, rowsOk]

-- Distinct roots must not share an image.
example : ¬check (2, [(0, 1)], 2, []) (0, [], [(0, 0, 0), (1, 0, 0)]) := by
  simp [check, rowsOk]

-- An edge between different fibres must appear in the target, and conversely.
example : ¬edgesOk [(0, 1)] [] [(0, 0, 0), (1, 1, 0)] := by simp [edgesOk, linked]
example : ¬edgesOk [] [(0, 1)] [(0, 0, 0), (1, 1, 0)] := by simp [edgesOk, linked]

example : graphContractabilityDec ∈ Cslib.Complexity.NP := graphContractability_mem_NP

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
