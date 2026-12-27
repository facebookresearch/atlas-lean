/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBoundMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : resourceConstrainedSchedulingPrecedenceZeroOrBoundDec ∈ Cslib.Complexity.NP :=
  resourceConstrainedSchedulingPrecedenceZeroOrBound_mem_NP

private def runCheck (i : Inst) (c : Cert) := verify (bitEncode i, bitEncode c)

-- No anchor entry is needed for an empty task set.
example : runCheck ((2, 1, [1], [], 1), []) (0, []) = true := by decide +kernel

-- Two tasks may share a slot if only one needs the resource.
example : runCheck ((2, 1, [3], [[0], [3]], 1), []) (2, [(1, 0), (0, 0)]) = true := by
  decide +kernel

-- Repeating the last task cannot hide a missing predecessor.
example : runCheck ((2, 1, [1], [[0], [0]], 1), []) (2, [(1, 0), (1, 0)]) = false := by
  decide +kernel

-- Full demands conflict even with two processors.
example : runCheck ((2, 1, [1], [[1], [1]], 1), []) (2, [(0, 0), (1, 0)]) = false := by
  decide +kernel

-- Three tasks exceed the processor count even with no demands.
example : runCheck ((2, 1, [1], [[0], [0], [0]], 1), [])
    (3, [(0, 0), (1, 0), (2, 0)]) = false := by decide +kernel

-- Increasing slots do not excuse a missing transitive edge.
example : runCheck ((2, 1, [1], [[0], [0], [0]], 3), [(0, 1), (1, 2)])
    (3, [(0, 0), (1, 1), (2, 2)]) = false := by decide +kernel

example : runCheck ((2, 1, [1], [[0], [0]], 2), [(0, 1)]) (2, [(0, 1), (1, 0)]) = false := by
  decide +kernel

example : verify ([true], []) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
