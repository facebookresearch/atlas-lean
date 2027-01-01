/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesHardness
import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesIntegralFlowHomologousArcsUnitCapacitiesMemNP
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to unit-capacity integral flow with homologous arcs -/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesHardness

open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacities

-- Without edges, only the arc from the source to the sink is left.
example : network [] = (2, [(0, 1, 1)], 0, 1, 1, []) := rfl

-- One edge: its ends are the vertices `2` and `3`, and its colors the vertices `4`, `5` and `6`.
example : network [(4, 7)] = (7,
    [(0, 1, 1), (0, 2, 1), (0, 3, 1), (2, 4, 1), (2, 5, 1), (2, 6, 1), (3, 4, 1), (3, 5, 1),
      (3, 6, 1), (4, 0, 1), (5, 0, 1), (6, 0, 1)], 0, 1, 1,
    [((0, 1), (0, 2)), ((2, 4), (2, 4)), ((2, 5), (2, 5)), ((2, 6), (2, 6)),
      ((0, 1), (0, 3)), ((3, 4), (3, 4)), ((3, 5), (3, 5)), ((3, 6), (3, 6))]) := rfl

-- The second end of `(4, 7)` and the first end of `(7, 9)` are tied color by color.
example : ((3, 5), (7, 10)) ∈ homologous [(4, 7), (7, 9)] ∧
    ((3, 5), (7, 11)) ∉ homologous [(4, 7), (7, 9)] ∧
    ((2, 5), (7, 10)) ∉ homologous [(4, 7), (7, 9)] := by decide

-- The triangle has a proper 3-coloring, and the complete graph on four vertices has none.
example : IntegralFlowHomologousArcsFeasible (network [(0, 1), (0, 2), (1, 2)]) :=
  feasible_of_coloring (c := fun v => Fin.ofNat 3 v) (by unfold Karp.ColProper; decide)

example : ¬ IntegralFlowHomologousArcsFeasible
    (network [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  intro h
  obtain ⟨c, hc⟩ := coloring_of_feasible h
  simp only [Karp.ColProper, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at hc
  generalize c 0 = a, c 1 = b, c 2 = d, c 3 = e at hc
  revert a b d e
  decide

-- The two halves of NP-completeness are about the same decision problem.
example : NPComplete integralFlowHomologousArcsUnitCapacitiesDec :=
  NPComplete.mk integralFlowHomologousArcsUnitCapacities_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_integralFlowHomologousArcsUnitCapacities)

-- One reduction accepts the empty formula, and rejects a formula with an empty clause and a bit
-- string that encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    integralFlowHomologousArcsUnitCapacitiesDec (f (encodeCNF [])) = true ∧
    integralFlowHomologousArcsUnitCapacitiesDec (f (encodeCNF [[]])) = false ∧
    integralFlowHomologousArcsUnitCapacitiesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_integralFlowHomologousArcsUnitCapacities
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨σ, hσ⟩
  simpa using hσ [] (by simp)

end CSLibExtTest.Complexity.NPComplete.IntegralFlowHomologousArcsUnitCapacitiesHardness
