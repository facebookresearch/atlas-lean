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
`PMPM2|chains; p_i=1|Σw_iC_i`):
- well-formedness on a degenerate zero-size item list (`p = 1, B = 0`);
- a single-bin positive yes-instance (`p = 1, B = 4`);
- a two-bin positive yes-instance with interleaved bin indices (`p = 2, B = 6`);
- a two-bin positive odd-parity no-instance (`p = 2, B = 7`);
- direct regressions on the raw emitted job count, precedence arcs, closing weights, and bound of
  `toMPM 1 4 [1, 1, 1, 1]`.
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

-- Two-bin yes-instance with interleaved indices (`p = 2, B = 6`, even indices in bin 0,
-- odd indices in bin 1): well-formed and feasible.
example : WellFormed (toMPM 2 6 [1, 2, 1, 2, 2, 1, 2, 1]) ∧
    MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible
      (toMPM 2 6 [1, 2, 1, 2, 2, 1, 2, 1]) := by
  refine ⟨toMPM_wellFormed 2 6 [1, 2, 1, 2, 2, 1, 2, 1] (by decide) rfl rfl, ?_⟩
  rw [toMPM_feasible_iff 2 6 [1, 2, 1, 2, 2, 1, 2, 1] (by decide) rfl (by decide) rfl]
  exact ⟨fun i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩, by decide, by decide⟩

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

-- Direct regression on raw emitted fields of `toMPM 1 4 [1, 1, 1, 1]`:
-- `24` jobs (`12` skeleton + `4 * 3` item jobs), objective bound `49 * 12 * 13 + 42 = 7686`,
-- skeleton/item arcs and separator breaks, and weights `W = 49` vs closing weight `W + 1 = 50`.
example :
    (toMPM 1 4 [1, 1, 1, 1]).1.1.2.1.length = 24 ∧
    (toMPM 1 4 [1, 1, 1, 1]).1.1.2.2 = 7686 ∧
    (0, 1) ∈ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (10, 11) ∈ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (11, 12) ∉ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (12, 13) ∈ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (13, 14) ∈ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (14, 15) ∉ (toMPM 1 4 [1, 1, 1, 1]).1.2 ∧
    (toMPM 1 4 [1, 1, 1, 1]).2[11]? = some 49 ∧
    (toMPM 1 4 [1, 1, 1, 1]).2[13]? = some 49 ∧
    (toMPM 1 4 [1, 1, 1, 1]).2[14]? = some 50 ∧
    (toMPM 1 4 [1, 1, 1, 1]).2[23]? = some 50 := by
  decide

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
