/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to the unit open shop with release dates -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- At a signal test only one guard stays at offset one. At a pin both stay there.
example : (stop 3 0 0 0, stop 3 0 0 1) = (1, 10) ∧
    (stop 3 1 0 0, stop 3 1 0 1) = (1, 1) := by decide

-- Two vertices of different colors can share the edge test, including its unshifted slot.
example : UnitOpenShopTransportationDelaysReleaseTimesFeasible
    (pack (rows ([false, false], [(0, 1)]))) := by
  apply writeColor (f := fun i => if i = 0 then 0 else 1)
  simp [Cslib.Complexity.Karp.ColProper]

-- The empty conjunction is satisfiable. The empty clause and an undecodable input are not.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitOpenShopTransportationDelaysReleaseTimesDec (f (encodeCNF [])) = true ∧
    unitOpenShopTransportationDelaysReleaseTimesDec (f (encodeCNF [[]])) = false ∧
    unitOpenShopTransportationDelaysReleaseTimesDec (f []) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_unitOpenShopTransportationDelaysReleaseTimes
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
