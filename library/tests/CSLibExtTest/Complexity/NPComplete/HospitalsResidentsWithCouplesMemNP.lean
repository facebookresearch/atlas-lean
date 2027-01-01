/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples

-- Resident numbers are not positions. The single comes first, followed by both members
-- of a couple who want the same hospital.
private abbrev exampleMarket : HospitalsResidentsWithCouplesInstance :=
  ([(2, [50, 17, 4])], [(4, [0])], [((50, 17), [(0, 0)])])

example : placement exampleMarket [1, 0, 0] 4 = none := by decide

example : assigned exampleMarket (placement exampleMarket [1, 0, 0]) 0 = [50, 17] := by
  decide

-- A truncated certificate leaves the second partner unassigned, violating joint placement.
example : ¬ IsMatching exampleMarket (placement exampleMarket [1, 0]) := by
  intro h
  have := h.2.1 ((50, 17), [(0, 0)]) (by decide)
  simp [placement, code, residents] at this

-- With just the single assigned, the couple can take one vacancy and displace the single.
example : BlockedByCoupleAndPair exampleMarket (placement exampleMarket [0, 1, 1]) := by
  refine ⟨((50, 17), [(0, 0)]), by decide, (0, 0), by decide, by decide, by decide, ?_,
    Or.inr (Or.inr (Or.inl ⟨rfl, by decide, Or.inl ⟨4, by decide, ?_⟩⟩))⟩
  · change (0, 0) ∈ [(0, 0)]
    decide
  · unfold Prefers
    decide

example : check exampleMarket [1, 0, 0] = true := by decide

example : check exampleMarket [1, 0] = false := by decide

example : check exampleMarket [0, 1, 1] = false := by decide

-- Only the first partner would move. This blocks with one hospital, not with a pair.
private abbrev moveMarket : HospitalsResidentsWithCouplesInstance :=
  ([(2, [50, 17]), (1, [50])], [], [((50, 17), [(1, 0), (0, 0)])])

example : blockHospital moveMarket [0, 0] = true ∧ blockPair moveMarket [0, 0] = false := by
  decide

example : check moveMarket [0, 0] = false ∧ check moveMarket [1, 0] = true := by decide

example : hospitalsResidentsWithCouplesDec ∈ Cslib.Complexity.NP :=
  hospitalsResidentsWithCouples_mem_NP

end MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
