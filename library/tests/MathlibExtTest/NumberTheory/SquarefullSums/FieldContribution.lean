/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.FieldContribution
import Mathlib.Tactic.Positivity

/-!
# Positive contribution without extra splitting requirements
-/

open MathlibExt.NumberTheory.SquarefullSums

open Filter Finset NumberField Real

example {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)
    (hp : p ≠ 2) :
    ∀ᶠ J : ℕ in atTop, ∃ n : ℕ, n ≤ 2 ^ (192 * J) ∧
      (∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b) ∧
      ∀ q ∈ n.primeFactors, Split p q := by
  filter_upwards [E.contribution hp ∅ (by simp), eventually_gt_atTop 0] with J h hJ
  obtain ⟨s, hs, h⟩ := h
  have hn : s.Nonempty := by
    by_contra! he
    have hp' := (Fact.out : p.Prime).pos
    simp only [he, sum_empty, mul_zero] at hs
    exact (show 0 < √J * (p : ℝ)⁻¹ by positivity).not_ge hs
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, (h n hn).1, (h n hn).2.1, (h n hn).2.2.1⟩
