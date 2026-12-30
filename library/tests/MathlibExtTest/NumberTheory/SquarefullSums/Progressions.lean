/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.Progressions

/-!
# Arbitrarily large reciprocal mass for the radicands
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example (M : ℝ) : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧
    M < ∑ p ∈ s, (p : ℝ)⁻¹ := by
  obtain ⟨s, hs, hM⟩ := rich_progression (show 0 < 4 by decide) (Nat.coprime_one_left 4) M
  exact ⟨s, fun _ hp => hs hp, hM⟩
