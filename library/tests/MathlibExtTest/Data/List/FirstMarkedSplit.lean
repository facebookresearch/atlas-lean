/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.FirstMarkedSplit

/-! Taking the first marked copy leaves every different obligation in the suffix. -/

namespace FirstMarkedSplit.Tests

example : ∃ i ∈ ({1,2} : Finset ℕ), ∃ p q, [0,1,1,2] = p ++ i::q ∧
    (∀ j ∈ p, j ∉ ({1,2} : Finset ℕ)) ∧ ∀ j ∈ ({1,2} : Finset ℕ).erase i, j ∈ q := by
  apply List.exists_first_mark_split _ (by simp)
  intro j h; simp at h; rcases h with rfl|rfl <;> simp

end FirstMarkedSplit.Tests
