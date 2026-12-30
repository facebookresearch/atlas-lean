/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleAssemblyLineBalancingMemNP

/-!
# Checks for the SIMPLE ASSEMBLY LINE BALANCING verifier

Each check runs the verifier on bit strings: an encoded instance and an encoded certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleAssemblyLineBalancingMemNP

open MetaMathlibExt.Complexity.NPComplete.SimpleAssemblyLineBalancing
open MetaMathlibExt.BitstringEncoding

example : simpleAssemblyLineBalancingDec ∈ Cslib.Complexity.NP :=
  simpleAssemblyLineBalancing_mem_NP

-- Two tasks of time `1` with the arc `0 → 1`, both at station `0`, with ranks `0, 1`; the row of
-- each task lists the times `1, 1` of the tasks at its station.
private def chain : Cert := ([0, 0], [0, 1], [0, 1], [[1, 1], [1, 1]])

-- At the exact budget, cycle time `2` and one station, the certificate is accepted.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode chain) = true := by
  decide +kernel

-- Just below it, with cycle time `1`, the station load `2` exceeds the cycle time, and the
-- certificate is rejected.
example : verify (bitEncode (([1, 1], [(0, 1)], 1, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode chain) = false := by
  decide +kernel

-- Ranks that do not grow along the arc `0 → 1` are rejected.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([0, 0], [1, 0], [0, 1], [[1, 1], [1, 1]]) : Cert)) = false := by
  decide +kernel

-- A task may not sit at an earlier station than its predecessor, and every station must be below
-- the number of stations.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 2) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([1, 0], [0, 1], [0, 1], [[1, 0], [0, 1]]) : Cert)) = false := by
  decide +kernel

example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([0, 1], [0, 1], [0, 1], [[1, 0], [0, 1]]) : Cert)) = false := by
  decide +kernel

-- The list of task indices must contain task `0`, and with every listed task `l` also `l + 1`
-- while that is a task.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([0, 0], [0, 1], [1], [[1, 1], [1, 1]]) : Cert)) = false := by
  decide +kernel

example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([0, 0], [0, 1], [0], [[1, 1], [1, 1]]) : Cert)) = false := by
  decide +kernel

-- The row of a task must cover the time of every task at its station, even when every row sums
-- to at most the cycle time.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([0, 0], [0, 1], [0, 1], [[1, 0], [0, 1]]) : Cert)) = false := by
  decide +kernel

-- Malformed encodings are rejected: a truncated certificate, and an instance string that does not
-- decode.
example : verify (bitEncode (([1, 1], [(0, 1)], 2, 1) : SimpleAssemblyLineBalancingInstance),
    (bitEncode chain).dropLast) = false := by
  decide +kernel

example : verify ([true], bitEncode chain) = false := by
  decide +kernel

-- With no tasks, the empty certificate is accepted even with no stations.
example : verify (bitEncode (([], [], 0, 0) : SimpleAssemblyLineBalancingInstance),
    bitEncode (([], [], [], []) : Cert)) = true := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.SimpleAssemblyLineBalancingMemNP
