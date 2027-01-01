/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.FiniteSupportGaps

open MathlibExt.NumberTheory.SmoothNumberGaps

-- Neighboring numbers with both supports in a fixed finite set.
example (S : Finset ℕ) :
    ∃ N : ℕ, ∀ x : ℕ, 0 < x → x.primeFactors ⊆ S → (x + 1).primeFactors ⊆ S → x ≤ N := by
  obtain ⟨N, hN⟩ := finite_support_gap_bound S 1
  exact ⟨N, fun x hx => hN x (x + 1) hx (Nat.lt_succ_self _) le_rfl⟩
