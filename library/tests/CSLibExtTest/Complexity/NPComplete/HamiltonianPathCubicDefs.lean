/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicDefs

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathCubicDec (bitEncode i) = true ↔
      CubicWellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathCubicDec, bitDecode_bitEncode]

example (x : List Bool) (h : bitDecode (α := HamiltonianPathUndirectedInstance) x = none) :
    hamiltonianPathCubicDec x = false := by
  simp [hamiltonianPathCubicDec, h]

-- Degree three would hold vacuously on the empty graph.
example : ¬ CubicWellFormed (0, []) := by
  simp [CubicWellFormed, WellFormed]

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicDefs
