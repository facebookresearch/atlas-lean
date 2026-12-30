/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020

/-! Tests for the obstruction to non-negatively curved expanders. -/

namespace MathlibExtTest.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020

open MathlibExt.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020Wanted

example (Δ : ℕ) : ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → G.Connected →
    (∀ x, G.degree x ≤ Δ) → SecondEigenvalueAtMost G (3 / 4) →
    ¬ IsNonnegativelyCurved G := by
  classical
  by_contra! h
  apply nonnegativelyCurvedExpandersExist_refuted
  exact ⟨Δ, 3 / 4, by norm_num, h⟩

end MathlibExtTest.GraphTheory.NonnegativelyCurvedExpandersAMR39Problem0020
