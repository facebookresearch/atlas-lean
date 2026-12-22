/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP

/-!
# Tests of the connected partition verifier

The two entry lists describe singleton parts. Vary one condition at a time: disjointness,
coverage and the bound on each part.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open BitstringEncoding
open GraphColoring (GraphColoringInstance)
open MaximumWeightConnectedSubgraph (Certificate)

private def point (v : ℕ) := bitEncode ([(v, v, 0, 0, 0)] : Certificate)

private def isolated (n k : ℕ) := bitEncode ((n, [], k) : GraphColoringInstance)

example : partitionCheck (isolated 2 1) (point 0) (point 1) = true := by decide
example : partitionCheck (isolated 2 1) (point 0) (point 0) = false := by decide
example : partitionCheck (isolated 3 2) (point 0) (point 1) = false := by decide
example : partitionCheck (isolated 2 0) (point 0) (point 1) = false := by decide

-- The polynomial-time verifier rejects a truncated input for every witness.
example (w : List Bool) : check [true] w = false := rfl

example : cutIntoConnectedComponentsBoundedSizeDec ∈ Cslib.Complexity.NP :=
  cutIntoConnectedComponentsBoundedSize_mem_NP

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
