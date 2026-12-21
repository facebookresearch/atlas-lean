/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningMemNP

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

/-- Two actions, `∅ → {1}` and `{1} → {2}`. -/
private abbrev shortPlanActions : List (List ℕ × List ℕ) := [([], [1]), ([1], [2])]

/-- The plan `0, 0, 1, 0` repeats its first action and reaches `{1, 2}` from `∅`. -/
private theorem result_shortPlanActions :
    result shortPlanActions ∅ [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] =
      some {1, 2} := by
  decide

/-- Shortening reaches the same state with distinct actions, at most one per action. -/
example : ∃ q : List (Fin shortPlanActions.length),
    q.Nodup ∧ q.length ≤ 2 ∧ result shortPlanActions ∅ q = some {1, 2} := by
  obtain ⟨q, hq, -, hlen, hres⟩ := exists_nodup_result_eq result_shortPlanActions
  exact ⟨q, hq, hlen, hres⟩

/-- A plan that applies no action is already short. -/
example : ∃ q : List (Fin shortPlanActions.length),
    q.Nodup ∧ q.length ≤ 0 ∧ result shortPlanActions {5} q = some {5} := by
  obtain ⟨q, hq, hlen, -, hres⟩ :=
    exists_nodup_result_eq (O := shortPlanActions) (S := {5}) (p := []) rfl
  exact ⟨q, hq, hlen, hres⟩

/-- OPTIMAL DELETE-FREE PLANNING belongs to NP. -/
example : optimalDeleteFreePlanningDec ∈ Cslib.Complexity.NP :=
  optimalDeleteFreePlanning_mem_NP

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
