/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Threshold

/-!
# The length estimate with a kernel of order six
-/

open DistinguishingSet

example {b : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 4) :
    36 * 32 * (3 + b) ≤ 2 ^ 26 := by
  apply combined_length (m := 6) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by decide) (le_trans (by decide : 6 ≤ (2 ^ 26) ^ 1)
      (Nat.pow_le_pow_right (by decide) hb))
  intro r hr h
  have := hr.two_le
  rcases show r = 2 ∨ r = 3 by omega with rfl | rfl <;> decide

example : ∃ K : ℕ, ∀ n : ℕ, K < n → ∃ l : ℕ, 324 * l ^ 2 < n ∧ n < 2 ^ l := by
  obtain ⟨K, _, h⟩ := degree_parameters
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨l, _, h₁, h₂, _⟩ := h n hn
  exact ⟨l, h₁, h₂⟩
