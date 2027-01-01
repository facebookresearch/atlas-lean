/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderedSwitch.Labels

open OrderedSwitch

/-- Even the empty pattern can be refined to exclude consecutive occurrences. -/
example : ∃ s : Finset ℤ, (∃ M : ℤ, 0 < M ∧ M ∈ matchesAt s) ∧
    ∀ j ∈ matchesAt s, j + 1 ∉ matchesAt s := by
  obtain ⟨s, _, hs⟩ := matchesAt_separate ∅ 1
  obtain ⟨M, hM, hm⟩ := matchesAt_period s
  refine ⟨s, ⟨M, hM, hm M dvd_rfl⟩, fun j hj h ↦ ?_⟩
  have := hs j hj (j + 1) h (by omega)
  omega
