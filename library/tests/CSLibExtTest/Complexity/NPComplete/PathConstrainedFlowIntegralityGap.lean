/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap

open BitstringEncoding PathConstrainedNetworkFlow
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)

example : Cslib.Complexity.NPComplete pathConstrainedFlowIntegralityGapDec :=
  pathConstrainedFlowIntegralityGap_npComplete

-- A singleton path can have arbitrarily large amount but carries no arc flow.
private abbrev singletonPath : PathConstrainedFlowIntegralityGapInstance :=
  (2, [], 0, 1, [[1]])

example : pathConstrainedFlowIntegralityGapDec (bitEncode singletonPath) = true := by
  have hw : WellFormed singletonPath := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
    simp only [toParent, List.mem_singleton, forall_eq]
    exact ⟨by decide, 1, 1, by simp [DirectedTwoDisjointConnectingPaths.IsDirectedPath]⟩
  have hf : NoIntegralityGapFeasible singletonPath := by
    refine ⟨by decide, by decide, fun _ => 0, ?_, fun q _ _ => ?_⟩
    · simp [IsFeasibleFlow, pathFlow, capacity, toParent, singletonPath]
    · simp [pathFlow, toParent, singletonPath, Finset.sum_filter]
  simp [pathConstrainedFlowIntegralityGapDec, hw, hf]

-- With the same paths and capacities, coincident terminals invalidate the instance.
example : pathConstrainedFlowIntegralityGapDec
    (bitEncode ((2, [], 1, 1, [[1]]) : PathConstrainedFlowIntegralityGapInstance)) = false := by
  simp [pathConstrainedFlowIntegralityGapDec, WellFormed, PathConstrainedNetworkFlow.WellFormed,
    toParent]

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedFlowIntegralityGap
