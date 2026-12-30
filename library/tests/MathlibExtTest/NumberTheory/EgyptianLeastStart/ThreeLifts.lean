/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.ThreeLifts

/-!
# A single bound works for all odd primes in the target interval
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

open Filter Real

example : ∀ᶠ t : ℕ in atTop, ∃ U, (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 100 * t → Covers p U) ∧
    100 * (t : ℝ) ≤ 440000000 * t * log t * log (log t) ^ 3 := by
  filter_upwards [three_lifts] with t ht
  obtain ⟨U, hU, hh⟩ := ht
  exact ⟨U, hU.2, le_trans (by exact_mod_cast le_height t hU.1) hh⟩
