/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingHardness

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    twoDedicatedProcessorPrecedenceSchedulingDec :=
  satDec_polyManyOneRed_twoDedicatedProcessorPrecedenceScheduling

-- An incomplete unary header, trailing adjacency data, and an oversized target are rejected.
example : reduce [true] = bitEncode noInstance := by decide
example : reduce [false, false, true] = bitEncode noInstance := by decide
example : reduce [true, false, false] = bitEncode noInstance := by decide

-- The empty graph has a clique of size zero.
example : reduce [false, false] = bitEncode yesInstance := by decide

-- The unique edge on three vertices is {0, 2}. The remaining vertex and its pairs use late slots.
example : reduce [true, true, false, true, true, true, false, true, false, false] =
    bitEncode (gadget 3 2 [(0, 2)]) := rfl

example : DedicatedProcessorsFeasible (gadget 3 2 [(0, 2)]) :=
  feasible_iff_slots.mpr (slots_complete (by decide) {0, 2} (by decide) (by decide))

-- With no edge, not all four pair jobs fit in the first pair block.
example : ¬DedicatedProcessorsFeasible (gadget 2 2 []) := by
  intro h
  obtain ⟨s, hc, hs⟩ := slots_sound (by decide) (feasible_iff_slots.mp h)
  have hu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc)
  have hp := hs (0, 1) (by simp [hu])
  simp [allowed] at hp

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
