/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceMemNP

/-!
# Unit-resource chain scheduling: certificate checks
-/

namespace CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling (bound)

example : resourceConstrainedSchedulingChainsUnitResourceDec ∈ Cslib.Complexity.NP :=
  resourceConstrainedSchedulingChainsUnitResource_mem_NP

-- With no tasks the index list and the schedule may both be empty.
example : verify (bitEncode (((2, 1, [1], [], 1), []) : Instance),
    bitEncode ((0, [], []) : Cert)) = true := by
  simp [verify, check, shape, bound, orderCheck, slotCheck]

-- The long edge is transitive, not a second immediate successor. Repeated pairs are allowed.
private def chain : Instance :=
  ((2, 1, [1], [[1], [0], [1]], 3), [(0, 1), (1, 2), (0, 2), (0, 1)])

example : check (chain, 3, [0, 1, 2], [0, 1, 2]) := by
  simp [check, shape, bound, orderCheck, cover, slotCheck, chain, List.range_succ]

example : ¬ check (chain, 3, [0, 1, 1], [0, 1, 2]) := fun h => by
  have : [0, 1, 1] = List.range 3 := h.2.1
  contradiction

example : ¬ orderCheck ((2, 1, [1], [[0], [0], [0]], 3), [(0, 1), (0, 2)]) [0, 1, 2] := by
  simp [orderCheck, cover]

-- Two processors can share a slot only if at most one of their tasks needs the resource.
example : slotCheck ((2, 1, [1], [[1], [0]], 1), []) [0, 1] [0, 0] := by
  unfold slotCheck
  decide

example : ¬ slotCheck ((2, 1, [1], [[1], [1]], 1), []) [0, 1] [0, 0] := by
  unfold slotCheck
  decide

example : ¬ slotCheck ((2, 1, [1], [[0], [0], [0]], 1), []) [0, 1, 2] [0, 0, 0] := by
  unfold slotCheck
  decide

example (w : List Bool) : verify ([], w) = false := by
  have hx : bitDecode (α := Instance) [] = none := rfl
  simp [verify, hx]

end CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceMemNP
