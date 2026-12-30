/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetLocallyConnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetLocallyConnectedDec, bitDecode_bitEncode]

-- A vertex without neighbours has an empty neighbourhood, which is not connected.
example : ¬ WellFormed ((1, [], 1) : TriangleFreeIndependentSetInstance) := fun h => by
  obtain ⟨⟨v, hv⟩⟩ := (h.2.2.2 0).nonempty
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hv

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
