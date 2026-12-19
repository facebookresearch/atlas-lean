/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedOuterplanarSubgraphInstance) :
    connectedOuterplanarSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedOuterplanarSubgraphFeasible i := by
  simp [connectedOuterplanarSubgraphDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, with its endpoints, is a connected outerplanar graph. -/
example :
    connectedOuterplanarSubgraphDec
        (bitEncode ((2, [(0, 1)], 1) : ConnectedOuterplanarSubgraphInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 1)], List.Sublist.refl _,
    le_rfl, ?_, ?_⟩
  · have : Nonempty (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).support :=
      ⟨⟨0, 1, by simp [Cslib.Complexity.Karp.edgeGraph]⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases u with ⟨u, -⟩
    rcases v with ⟨v, -⟩
    fin_cases u <;> fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
    · exact SimpleGraph.Adj.reachable (by simp [Cslib.Complexity.Karp.edgeGraph])
    · rfl
  · refine ⟨fun v => v.1.val, fun a b h => Subtype.ext (Fin.ext h), fun _ => 0, fun _ _ h => ?_⟩
    obtain ⟨v, w, x, y, -, -, -, -, -, -, h⟩ := h
    have := v.1.isLt
    have := y.1.isLt
    simp only at h
    omega

/-- A budget above the number of listed edges is malformed. -/
example :
    connectedOuterplanarSubgraphDec
        (bitEncode ((2, [(0, 1)], 2) : ConnectedOuterplanarSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : ConnectedOuterplanarSubgraphInstance) := by
    unfold WellFormed; decide
  simp [connectedOuterplanarSubgraphDec, bitDecode_bitEncode, hw]

/-- A budget of `0` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : ConnectedOuterplanarSubgraphInstance) := by
  unfold WellFormed; decide

/-- An edge listed in both orientations is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : ConnectedOuterplanarSubgraphInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedOuterplanarSubgraphDec [true] = false := by
  have h : bitDecode (α := ConnectedOuterplanarSubgraphInstance) [true] = none := rfl
  simp [connectedOuterplanarSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
