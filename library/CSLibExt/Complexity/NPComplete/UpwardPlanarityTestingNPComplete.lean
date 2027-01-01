/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingDefs
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingMemNP
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Augment
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Exactness
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.PolyMesh
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Rails
import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Recovery
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Upward planarity testing is NP-complete

The verifier uses an ordered triangular extension of the nonisolated vertices. For the
reduction, encode a monotone formula by a weighted grid and replace its primal links by
ladders. Recovering the signed balance and drawing a balanced mesh give the two directions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory MonotoneThreeSat

private theorem Grid.draw {d : Grid} (h : Grid.Valid d) (b : Grid.Balanced d) :
    UpwardPlanarityTestingFeasible (Grid.emit d) :=
  Grid.draw_of_exactness Grid.Patch.Cover.exactness h b

private theorem fromMonotoneThreeSat :
    Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec upwardPlanarityTestingDec := by
  obtain ⟨w, hw, spec⟩ := exists_grid_reduction
  have poly := IsPolyTime.comp Grid.emit_polyRaw.isPolyTime
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ⟨_, IsPolyTime.comp hw poly, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  obtain ⟨h, eq⟩ := spec x
  simp only [eq, Function.comp_apply, upwardPlanarityTestingDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨fun b => ⟨Grid.wellFormed (Grid.draw h b), Grid.draw h b⟩,
    fun g => Grid.recover h g.2⟩

/-- **UPWARD PLANARITY TESTING is NP-complete.** Source: Garg and Tamassia (2001); straight-line
form by Di Battista and Tamassia (1988). -/
public theorem upwardPlanarityTesting_npComplete :
    upwardPlanarityTestingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L upwardPlanarityTestingDec :=
  ⟨upwardPlanarityTesting_mem_NP,
    fun L hL => (monotoneThreeSat_npComplete.2 L hL).trans fromMonotoneThreeSat⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
