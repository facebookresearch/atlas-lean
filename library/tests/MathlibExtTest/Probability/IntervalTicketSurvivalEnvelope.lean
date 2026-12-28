/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntervalTicketSurvivalEnvelope
import Mathlib.Tactic

/-!
# Tests for unique interval inventory at the pooled survival optimum

## References

* [S. P. Vadhan, *Pseudorandomness* (§3.5.4, Definition 3.29, p. 71)][vadhan2012pseudorandomness]
-/

namespace IntervalTicketSurvivalEnvelopeTest
open Finset MathlibExt.Probability.IntervalTicketSurvivalEnvelope

-- Occupancies 2,1,2: one long-lived ticket plus one ticket at each outer date.
example :
    let w := fun i j : ℕ ↦ if (i, j) ∈ ({(0, 3), (0, 1), (2, 3)} : Finset _) then (1 : ℤ) else 0
    survive 3 w 1 1 = 2 ∧ survive 3 w 2 2 = 1 ∧ survive 3 w 1 3 = 1 := by decide

-- Exercise `envelope` on occupancies (0, 2, 1, 2, 0) with unit weights.
example : ∃ w : ℕ → ℕ → ℤ,
    (∀ i j, i < j → j ≤ 3 → 0 ≤ w i j) ∧ survive 3 w 1 3 = 1 := by
  let d : ℕ → ℤ := fun i ↦ if i = 1 ∨ i = 3 then 2 else if i = 2 then 1 else 0
  have hnz : ∀ i, 0 ≤ d i := by intro i; dsimp [d]; split_ifs <;> omega
  obtain ⟨w, hw, hsurv, -⟩ := envelope 3 d hnz (by decide) (by decide)
    (fun _ _ ↦ 1) (fun _ _ _ _ ↦ by norm_num)
  refine ⟨w, hw, ?_⟩
  rw [hsurv 1 3 (by decide) (by decide)]
  decide

end IntervalTicketSurvivalEnvelopeTest
