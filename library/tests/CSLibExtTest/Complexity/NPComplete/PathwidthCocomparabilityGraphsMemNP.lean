/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsMemNP

/-!
# PATHWIDTH on cocomparability graphs is in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthCocomparabilityGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsInstance)
open MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

example : pathwidthCocomparabilityGraphsDec ∈ Cslib.Complexity.NP :=
  pathwidthCocomparabilityGraphs_mem_NP

-- A positive bound is required even if there are no vertices.
example : pathwidthCocomparabilityGraphsDec
    (bitEncode ((0, [], 0) : PathwidthChordalGraphsInstance)) = false := by
  classical
  simp [pathwidthCocomparabilityGraphsDec, WellFormed]

-- An undecodable string is rejected.
example : pathwidthCocomparabilityGraphsDec [] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [] = none := by decide
  simp [pathwidthCocomparabilityGraphsDec, h]

end CSLibExtTest.Complexity.NPComplete.PathwidthCocomparabilityGraphsMemNP
