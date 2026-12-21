/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RomanDominationHardness

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec romanDominationDec :=
  satDec_polyManyOneRed_romanDomination

-- The empty graph has no choices to make and uses the entire zero budget.
example : romanDominationDec (bitEncode (target 0 [])) = true := by
  have hb : ∀ e ∈ ([] : List Edge), e.1 < 0 ∧ e.2 < 0 ∧ e.1 ≠ e.2 := by simp
  simp only [romanDominationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed hb, feasible_of_color hb (fun _ => 0) (by simp [ColProper])⟩

-- Repeated and reversed input edges get distinct test vertices.
example : WellFormed (target 2 [(0,1), (0,1), (1,0)]) := by
  apply wellFormed
  simp

-- A test for color zero can use the second endpoint's color one, but not the first's zero.
example : (7, 12) ∈ gadget (some (0,1)) 2 ∧ (0, 12) ∉ gadget (some (0,1)) 2 := by
  decide

-- Equal endpoint colors leave a test undefended even if both choices have weight two.
example : ¬Defended 2 [(0,1)] (label 2 (fun _ => 0)) := by
  intro hd
  obtain ⟨u, he, hu⟩ := hd 12 (by decide) (by decide)
  have h : u = 0 ∨ u = 6 := by
    unfold label at hu
    split at hu <;> simp_all only [Fin.val_zero] <;> omega
  rcases h with rfl | rfl <;> revert he <;> decide

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
