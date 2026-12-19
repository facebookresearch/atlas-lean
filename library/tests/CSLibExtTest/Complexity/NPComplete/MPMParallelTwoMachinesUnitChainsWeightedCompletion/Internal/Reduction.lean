/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction

/-!
Smoke tests for the Stage 1 combinatorial reduction (`ExactFourBin` to
`PMPM2|chains; p_i=1|Σw_iC_i`).
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction

open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- Well-formedness on a degenerate zero-size item list (`p = 1, B = 0`).
example : WellFormed (toMPM 1 0 [0, 0, 0, 0]) :=
  toMPM_wellFormed 1 0 [0, 0, 0, 0] (by decide) rfl rfl

-- Positive yes-instance (`p = 1, B = 4, as = [1, 1, 1, 1]`): well-formed and feasible.
example : WellFormed (toMPM 1 4 [1, 1, 1, 1]) ∧
    MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (toMPM 1 4 [1, 1, 1, 1]) := by
  refine ⟨toMPM_wellFormed 1 4 [1, 1, 1, 1] (by decide) rfl rfl, ?_⟩
  rw [toMPM_feasible_iff 1 4 [1, 1, 1, 1] (by decide) rfl (by decide) rfl]
  exact ⟨fun _ => 0, by decide, by decide⟩

-- Positive no-instance (`p = 2, B = 7, as = [1, 1, 1, 1, 1, 3, 3, 3]`):
-- every item is odd, so no 4-element bin can sum to 7.
example : WellFormed (toMPM 2 7 [1, 1, 1, 1, 1, 3, 3, 3]) ∧
    ¬ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible
        (toMPM 2 7 [1, 1, 1, 1, 1, 3, 3, 3]) := by
  refine ⟨toMPM_wellFormed 2 7 [1, 1, 1, 1, 1, 3, 3, 3] (by decide) rfl rfl, ?_⟩
  rw [toMPM_feasible_iff 2 7 [1, 1, 1, 1, 1, 3, 3, 3] (by decide) rfl (by decide) rfl]
  rintro ⟨bin, hcard, hsum⟩
  have hodd : ∀ i : Fin [1, 1, 1, 1, 1, 3, 3, 3].length,
      ([1, 1, 1, 1, 1, 3, 3, 3].get i) % 2 = 1 := by decide
  have hmod : ∀ S : Finset (Fin [1, 1, 1, 1, 1, 3, 3, 3].length),
      (∑ i ∈ S, [1, 1, 1, 1, 1, 3, 3, 3].get i) % 2 = S.card % 2 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have ha1 := hodd a
      omega
  have h0 := hmod (Finset.univ.filter fun i => bin i = 0)
  rw [hcard 0, hsum 0] at h0
  omega

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
