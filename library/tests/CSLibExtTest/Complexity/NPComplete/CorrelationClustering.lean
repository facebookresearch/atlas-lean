/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CorrelationClustering

/-!
# CORRELATION CLUSTERING: membership and verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.CorrelationClustering

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

example : correlationClusteringDec ∈ Cslib.Complexity.NP := correlationClustering_mem_NP

private abbrev emptyCert : Certificate := (0, [], [], [])

example : verify (bitEncode (([], 0) : CorrelationClusteringInstance), bitEncode emptyCert) =
    true := by decide

example : verify (bitEncode (([], 0) : CorrelationClusteringInstance), []) = false := by decide

-- A missing instance frame is not the empty matrix.
example : verify ([], bitEncode emptyCert) = false := by decide

-- A positive edge with different diagonal entries. Splitting the two vertices costs one.
private abbrev positive : List (List Bool) := [[false, true], [true, true]]

private abbrev splitCert : Certificate := (2, [0, 1], [0, 1], [(0, 1)])

example : verify (bitEncode (positive, 1), bitEncode splitCert) = true := by decide
example : verify (bitEncode (positive, 0), bitEncode splitCert) = false := by decide

-- Neither omitting the disagreement nor omitting its second vertex works.
example : verify (bitEncode (positive, 1), bitEncode ((2, [0, 1], [0, 1], []) : Certificate)) =
    false := by decide
example : verify (bitEncode (positive, 1), bitEncode ((2, [0, 0], [0, 1], []) : Certificate)) =
    false := by decide

-- The reverse mistake: joining the endpoints of a negative edge.
example : verify (bitEncode ([[true, false], [false, true]], 1),
    bitEncode ((2, [0, 1], [0, 0], [(0, 1)]) : Certificate)) = true := by decide

-- Neither a ragged nor an asymmetric matrix can be repaired by the exception list.
example : verify (bitEncode ([[true, true], [true]], 1), bitEncode splitCert) = false := by decide
example : verify (bitEncode ([[true, false], [true, true]], 1), bitEncode splitCert) = false :=
  by decide

-- A noncanonical binary payload for the budget `2` still decodes.
example : verify (delimit (bitEncode positive) ++ [false], bitEncode splitCert) = true := by decide

end CSLibExtTest.Complexity.NPComplete.CorrelationClustering
