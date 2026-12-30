/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.PeriodicApproximation

open MathlibExt.NumberTheory.SquarefreeBinomial

example (T : Set ℕ) {D : ℕ} (hd : 0 < D) (h : Function.Periodic (· ∈ T) D) :
    ∃ d : ℝ, T.HasDensity d := by
  refine density_of_periodic_tests T fun ε hε => ⟨T, D, 0, hd, h, fun N => ⟨∅, ?_, ?_⟩⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    exact mul_nonneg hε.le (Nat.cast_nonneg _)
  · exact fun _ _ _ => Iff.rfl
