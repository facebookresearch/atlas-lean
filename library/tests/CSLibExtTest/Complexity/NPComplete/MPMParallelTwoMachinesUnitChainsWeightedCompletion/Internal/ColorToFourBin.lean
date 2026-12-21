/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin

/-!
Smoke tests for Stage 3 (`3-COLOR` to `3-DIMENSIONAL MATCHING`) and the combined combinatorial
reduction `colorToMPM` to `PMPM2|chains; p_i=1|Σw_iC_i`:
- yes-instance: 3 vertices with one edge `(0, 1)`;
- no-instance: `K_4`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin

open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
  (ThreeDimensionalMatchingFeasible)
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp (edgeGraph)

-- Stage 3 yes-instance: 3 vertices with one edge `(0, 1)` induces a 3DM and a feasible MPM instance.
example : ThreeDimensionalMatchingFeasible (13, colorTriples 3 [(0, 1)]) ∧
    WellFormed (colorToMPM 3 [(0, 1)]) ∧
    MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (colorToMPM 3 [(0, 1)]) := by
  have hcol : (edgeGraph 3 [(0, 1)]).Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 = 0 then 0 else 1) ?_⟩
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp [edgeGraph] at hadj ⊢
  exact ⟨(colorable_iff_threeDM 3 [(0, 1)] (by decide) (by decide) (by decide)).1 hcol,
    colorToMPM_wellFormed 3 [(0, 1)] (by decide) (by decide) (by decide),
    (colorToMPM_feasible_iff 3 [(0, 1)] (by decide) (by decide) (by decide)).1 hcol⟩

-- Combined no-instance: `K_4` is not 3-colorable, so `colorToMPM 4 k4Edges` is infeasible.
private def k4Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

example : WellFormed (colorToMPM 4 k4Edges) ∧
    ¬ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (colorToMPM 4 k4Edges) := by
  refine ⟨colorToMPM_wellFormed 4 k4Edges (by decide) (by decide) (by decide), ?_⟩
  rw [← colorToMPM_feasible_iff 4 k4Edges (by decide) (by decide) (by decide)]
  rintro ⟨col⟩
  obtain ⟨u, v, huv, hcol⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt col (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
  have hadj : (edgeGraph 4 k4Edges).Adj u v := by
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp [edgeGraph, k4Edges]
  exact col.valid hadj hcol

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
