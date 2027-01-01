/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilitySatDecPolyManyOneRedPlanarDegreeFourThreeColorability
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to planar 3-colorability of maximum degree four

A single polynomial-time reduction preserves acceptance of a two-variable formula and
rejection of both contradictory unit clauses and an incomplete unary prefix.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PlanarDegreeFourThreeColorabilitySatDecPolyManyOneRedPlanarDegreeFourThreeColorability

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    planarDegreeFourThreeColorabilityDec (f (encodeCNF [[(0, true), (1, true)],
      [(0, false)], [(1, true)]])) = true ∧
    planarDegreeFourThreeColorabilityDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    planarDegreeFourThreeColorabilityDec (f [true]) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_planarDegreeFourThreeColorability
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun k => decide (k = 1), by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have hpos : v 1 = true := by simpa using hv [(1, true)] (by simp)
    have hneg : v 1 = false := by simpa using hv [(1, false)] (by simp)
    exact Bool.noConfusion (hpos.symm.trans hneg)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end PlanarDegreeFourThreeColorabilitySatDecPolyManyOneRedPlanarDegreeFourThreeColorability
end CSLibExtTest.Complexity.NPComplete
