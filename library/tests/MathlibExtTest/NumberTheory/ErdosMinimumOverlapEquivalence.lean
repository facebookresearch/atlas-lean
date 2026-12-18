/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosMinimumOverlapEquivalence

/-! # Tests for the two formulations of the minimum-overlap limit -/

open Filter
open MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

example {b : ℝ} (hb : C₁ᵦ < b) :
    ∀ᶠ n : ℕ in atTop, MinOverlapQuotient n < b :=
  tendsto_order.mp continuousDiscreteEquivalence_holds |>.2 b hb

example {b : ℝ} (hb : b < C₁ᵦ) : ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ n : ℕ, N₀ ≤ n → ∀ A B : Finset ℤ,
      Disjoint A B → A ∪ B = Finset.Icc (1 : ℤ) (2 * n) → A.card = B.card →
        ∃ k : ℤ, b * n ≤ (Overlap A B k : ℝ) := by
  simpa only [sub_sub_cancel] using
    continuousDiscreteAsymptoticCharacterization_holds.1 (C₁ᵦ - b) (sub_pos.mpr hb)

example {c : ℝ} (hc : DiscreteUniversalLowerBound c) : c ≤ C₁ᵦ :=
  continuousDiscreteAsymptoticCharacterization_holds.2 hc
