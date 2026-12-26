/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

example : directedTwoCommodityIntegralFlowCommonTerminalsDec ∈ Cslib.Complexity.NP :=
  directedTwoCommodityIntegralFlowCommonTerminals_mem_NP

-- Commodity one goes through an intermediate vertex; commodity two travels directly.
-- The remaining vertices are isolated.
private def network (k : ℕ) : Instance :=
  ((2 ^ 50, [(0, 1, 3), (1, 2, 3), (0, 2, 5)], (0, 2, 3), (0, 2, 5)), [(0, 1, k)])

private def route (a : ℕ) : List Entry :=
  [((0, 1, 3), a, 0, a), ((1, 2, 3), 3, 0, 3), ((0, 2, 5), 0, 5, 5)]

-- Check the intermediate vertex and the sink against explicit contribution rows.
example : balance (route 3) [([3, 0, 0], 3), ([0, 3, 0], 3)] flow₁ 1 0 := by
  apply balance_complete (by exact List.Subset.refl _)
  unfold satisfies
  decide

example : balance (route 3) [([0, 0, 5], 5), ([0, 0, 0], 5)] flow₂ 2 5 := by
  apply balance_complete (by exact List.Subset.refl _)
  unfold satisfies
  decide

-- A valid sum table cannot make up for a prohibited commodity or missing inflow.
example : ¬check (network 2) (route 3, table (network 2) (route 3)) := by
  intro h
  exact absurd (h.2.2.2.2.2 (0, 1, 2) (by decide) _ (List.mem_cons_self ..) rfl).2
    (by decide)

example : ¬balance (route 2) (table (network 1) (route 2)) flow₁ 1 0 := by
  intro h
  exact absurd (balance_sound h).2 (by decide)

-- Multiplicity is checked by endpoints, not by the entire triple.
example (T : Table) : ¬distinct [(0, 1, 1), (0, 1, 2)] T := by
  intro h
  exact absurd (distinct_sound h) (by decide)

-- The framed binary payload [false] decodes as two, not zero.
example : canonical [true, false, false] = [true, false, true, true, false] :=
  canonical_frames [[false]]

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
