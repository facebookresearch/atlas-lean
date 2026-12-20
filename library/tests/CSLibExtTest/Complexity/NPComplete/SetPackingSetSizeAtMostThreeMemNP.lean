/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeMemNP

/-!
# SET PACKING with sets of size at most 3: NP membership tests

Two instances list a set more than once, the case where a packing may use only one copy of it.
`emptyTwice` lists the empty set twice beside two disjoint pairs and asks for three sets; it is a
yes-instance. `onlyEmpty` lists only two copies of the empty set and asks for two sets; it is well
formed but has no packing. The verifier that NP membership provides accepts a short certificate of
the first and no short certificate of the second. `setOfFour` holds a four-element set, so it lies
outside the size-three restriction although its singleton alone would pack.
-/

namespace CSLibExtTest.Complexity.NPComplete.SetPackingSetSizeAtMostThreeMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
open MetaMathlibExt.Complexity.NPComplete.SetPacking (SetPackingInstance SetPackingFeasible)

-- The universe `{0, 1, 2, 3}`, the sets `∅, {0, 1}, ∅, {2, 3}`, and the bound `3`.
private def emptyTwice : SetPackingInstance := (4, [[], [0, 1], [], [2, 3]], 3)

-- Accepted: one copy of the empty set with the two pairs packs three sets.
private theorem emptyTwice_accepted :
    setPackingSetSizeAtMostThreeDec (bitEncode emptyTwice) = true := by
  have hw : WellFormed emptyTwice := by unfold WellFormed SetPacking.WellFormed emptyTwice; decide
  have hp : SetPackingFeasible emptyTwice :=
    ⟨[[], [0, 1], [2, 3]], by decide, by decide, by decide, by decide⟩
  simpa [setPackingSetSizeAtMostThreeDec, bitDecode_bitEncode] using And.intro hw hp

-- The universe `{0}`, the sets `∅, ∅`, and the bound `2`.
private def onlyEmpty : SetPackingInstance := (1, [[], []], 2)

-- Well formed but rejected: a packing of two sets would be the whole list, which repeats the
-- empty set.
private theorem onlyEmpty_rejected :
    WellFormed onlyEmpty ∧ setPackingSetSizeAtMostThreeDec (bitEncode onlyEmpty) = false := by
  refine ⟨by unfold WellFormed SetPacking.WellFormed onlyEmpty; decide, ?_⟩
  simp only [setPackingSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  rintro - ⟨sub, hsub, hnd, hlen, -⟩
  simp only [onlyEmpty] at hsub hlen
  have hl : sub.length = 2 := le_antisymm (by simpa using hsub.length_le) hlen
  rw [hsub.eq_of_length (by simpa using hl)] at hnd
  exact absurd hnd (by decide)

-- The universe `{0, …, 4}`, the sets `{1, 2, 3, 4}` and `{0}`, and the bound `1`.
private def setOfFour : SetPackingInstance := (5, [[1, 2, 3, 4], [0]], 1)

example : setPackingSetSizeAtMostThreeDec (bitEncode setOfFour) = false := by
  have hw : ¬WellFormed setOfFour := by
    unfold WellFormed SetPacking.WellFormed setOfFour
    decide
  simp only [setPackingSetSizeAtMostThreeDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  exact fun h => absurd h hw

-- NP membership gives a polynomial `p` and a polynomial-time verifier `R`: some certificate of at
-- most `p (|x|)` bits passes on the encoding `x` of `emptyTwice`, and none passes on that of
-- `onlyEmpty`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode emptyTwice).length ∧ R (bitEncode emptyTwice, w)) ∧
      ¬∃ w, w.length ≤ p.eval (bitEncode onlyEmpty).length ∧ R (bitEncode onlyEmpty, w) := by
  obtain ⟨p, R, hR, hdec⟩ := setPackingSetSizeAtMostThree_mem_NP
  exact ⟨p, R, hR, (hdec _).1 emptyTwice_accepted,
    fun hw => by simpa [onlyEmpty_rejected.2] using (hdec _).2 hw⟩

end CSLibExtTest.Complexity.NPComplete.SetPackingSetSizeAtMostThreeMemNP
