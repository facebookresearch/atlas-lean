/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanSatDecPolyManyOneRedMultipurposeOpenShopPrecedenceMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to multipurpose open shop
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace
  MultipurposeOpenShopPrecedenceMakespanSatDecPolyManyOneRedMultipurposeOpenShopPrecedenceMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]
private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipurposeOpenShopPrecedenceMakespanDec (f (encodeCNF satisfiable)) = true ∧
    multipurposeOpenShopPrecedenceMakespanDec (f (encodeCNF contradictory)) = false ∧
    ∀ x, decodeCNF x = none → multipurposeOpenShopPrecedenceMakespanDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeOpenShopPrecedenceMakespan
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp [satisfiable] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h]
    apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨v, hv⟩ := (satDec_encodeCNF contradictory).mp accepted
    have ha := hv [(0, false)] (by simp [contradictory])
    have hb := hv [(1, false)] (by simp [contradictory])
    have hc := hv [(0, true), (1, true)] (by simp [contradictory])
    simp at ha hb hc
    grind

end
  MultipurposeOpenShopPrecedenceMakespanSatDecPolyManyOneRedMultipurposeOpenShopPrecedenceMakespan

end CSLibExtTest.Complexity.NPComplete
