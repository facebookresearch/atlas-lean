/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP

/-!
# Tests for the sparse undirected flow verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds

example : undirectedFlowWithLowerBoundsDec ∈ Cslib.Complexity.NP :=
  undirectedFlowWithLowerBounds_mem_NP

-- A two-edge path in a large vertex set. The first record lists the edge backwards.
private abbrev path : UndirectedFlowWithLowerBoundsInstance :=
  (2 ^ 60, [(1, 0, 1, 3), (1, 2, 2, 4)], 0, 2, 2)

-- Two entries for the same direction contribute to the same total.
example : check (path, [(0, 1, 1), (0, 1, 1), (1, 2, 2)]) = true := by decide

-- The aggregate exceeds capacity even though each individual transfer fits.
example : check (path, [(0, 1, 2), (0, 1, 2), (1, 2, 4)]) = false := by decide

-- Opposite flows are forbidden even if the net flow would be feasible.
example : check (path, [(0, 1, 3), (1, 0, 1), (1, 2, 2)]) = false := by decide

-- Flow is not conserved at the middle vertex.
example : check (path, [(0, 1, 1), (1, 2, 2)]) = false := by decide

-- An incomplete frame does not decode as a certificate.
example : bitDecode (α := List Transfer) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP
