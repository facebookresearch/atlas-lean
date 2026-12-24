/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Rewards

open MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Rewards

example : ∃ flag, RunLe prog 1 ⟨some .head, true, st 3 0 [true]⟩
    ⟨some .done, flag, st 3 0 [true]⟩ := by
  have hnil : bitEncode ([] : List WeightedEdge) = [] := rfl
  simpa [rewards, hnil] using run 3 0 [true] true

-- One reward precedes the previous encoded edge suffix.
example : ∃ flag, RunLe prog 4142 ⟨some .head, false, st 2 1 [true, false]⟩
    ⟨some .done, flag, st 2 0
      (delimit (bitEncode (EmitWeightedEdge.edge 0 2 1 false)) ++ [true, false])⟩ := by
  have hs : bitEncode (rewards 2 1) =
      delimit (bitEncode (EmitWeightedEdge.edge 0 2 1 false)) := by rfl
  simpa [hs] using run 2 1 [true, false] false

-- All vertices produce unit rewards in ascending order, despite the descending loop.
example : rewards 2 2 =
    [EmitWeightedEdge.edge 0 2 1 false, EmitWeightedEdge.edge 1 2 1 false] := rfl

example : ∃ flag, RunLe prog 9803 ⟨some .head, false, st 2 2 [true]⟩
    ⟨some .done, flag, st 2 0 (bitEncode (rewards 2 2) ++ [true])⟩ := by
  simpa using run 2 2 [true] false
