/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SolitaireUnoHardness
import CSLibExt.Computability.Complexity.Karp.HamPathCorrect

/-! # Tests for the reduction to SOLITAIRE UNO -/

namespace CSLibExtTest.Complexity.NPComplete.SolitaireUnoHardness

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.SolitaireUno
open MetaMathlibExt.BitstringEncoding

example : PolyManyOneRed Cslib.CookLevin.satDec solitaireUnoDec :=
  satDec_polyManyOneRed_solitaireUno

-- The two ends of an arc have the same number but different colours.
example : let u := Site.wing true 0 (Slot.c 2)
    let v := Site.wing false 1 (Slot.c 1)
    linked (readInput (Path.encodeP 0 1 2 [(0, 1)])) u v ∧
      (card (u, v)).1 ≠ (card (v, u)).1 ∧ (card (u, v)).2 = (card (v, u)).2 := by
  rw [read_encode]
  unfold linked
  decide

-- A path consisting of one vertex uses both terminal ports, with no arc between vertices.
example : solitaireUnoDec (bitEncode (deal (graph 0 0 1 []))) = true := by
  apply (solitaireUnoDec_eq_true_iff _).mpr
  refine ⟨_, bitDecode_bitEncode _, deal_wf (by decide) (by decide), (cards_iff _).mpr ?_⟩
  exact expand (p := [0]) ⟨by simp, rfl, by simp, rfl, rfl, by simp⟩

-- The fixed no-instance for undecodable input must not become a playable deck.
example : solitaireUnoDec (bitEncode (deal (readInput noHam))) = false := by
  rw [noHam, read_encode, Bool.eq_false_iff, ne_eq, solitaireUnoDec_eq_true_iff]
  simp only [bitDecode_bitEncode, Option.some.injEq, exists_eq_left', cards_iff]
  rintro ⟨_, hv⟩
  have h := (hamPathDec_encodeP 0 0 2 []).mpr (collapse hv)
  exact Bool.false_ne_true (hamPathDec_noHam.symm.trans h)

end CSLibExtTest.Complexity.NPComplete.SolitaireUnoHardness
