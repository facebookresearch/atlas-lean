/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ZigZagNumberlinkHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the Zig-Zag Numberlink reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink

open Cslib.CookLevin (encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zigZagNumberlinkDec :=
  satDec_polyManyOneRed_zigZagNumberlink

-- One reduction must distinguish an empty formula, an empty clause, and a truncated header.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    zigZagNumberlinkDec (f (encodeCNF [])) = true ∧
    zigZagNumberlinkDec (f (encodeCNF [[]])) = false ∧
    zigZagNumberlinkDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_zigZagNumberlink
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hy
    obtain ⟨_, hs⟩ := (satDec_encodeCNF _).mp hy
    obtain ⟨_, _, hm, _⟩ := hs [] (by simp)
    simp at hm
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink
