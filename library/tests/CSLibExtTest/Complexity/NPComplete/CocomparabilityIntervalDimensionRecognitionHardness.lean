/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-! # Small instances of the reduction from SAT to bounded interval dimension recognition -/

namespace MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

open Cslib.CookLevin Cslib.Complexity.Karp

-- The smallest dimension that the theorem covers.
example : Cslib.Complexity.PolyManyOneRed satDec
    (cocomparabilityIntervalDimensionRecognitionDec 3) :=
  satDec_polyManyOneRed_cocomparabilityIntervalDimensionRecognition 3 le_rfl

-- The graph without vertices gives two vertices without an edge, that is, a chain of two elements.
example (d : ℕ) : target d 0 [] = (2, []) := by
  refine Prod.ext rfl (List.eq_nil_iff_forall_not_mem.mpr fun ⟨u, v⟩ he => ?_)
  have h := mem_sideEdges.mp he
  simp only [sideSize, SideAdj, Cross] at h
  omega

-- Two adjacent vertices give a yes-instance for every `d ≥ 3`.
example (d : ℕ) (hd : 3 ≤ d) :
    CocomparabilityIntervalDimensionRecognitionFeasible d (target d 2 [(0, 1)]) := by
  rw [feasible_target_iff hd (by decide), colorable_iff_exists_colProper (by decide)]
  exact ⟨fun v => if v = 0 then 0 else 1, by simp [ColProper]⟩

-- A triangle, which needs all three colors, gives a yes-instance for every `d ≥ 3`.
example (d : ℕ) (hd : 3 ≤ d) : CocomparabilityIntervalDimensionRecognitionFeasible d
    (target d 3 [(0, 1), (0, 2), (1, 2)]) := by
  rw [feasible_target_iff hd (by decide), colorable_iff_exists_colProper (by decide)]
  exact ⟨fun v => ⟨v % 3, Nat.mod_lt v (by decide)⟩, by unfold ColProper; decide⟩

-- The complete graph on four vertices gives a no-instance for every `d ≥ 3`, although it has a
-- proper coloring with `d` colors when `d ≥ 4`.
example (d : ℕ) (hd : 3 ≤ d) : ¬CocomparabilityIntervalDimensionRecognitionFeasible d
    (target d 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  rw [feasible_target_iff hd (by decide)]
  exact not_colorable_noCol

end MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
