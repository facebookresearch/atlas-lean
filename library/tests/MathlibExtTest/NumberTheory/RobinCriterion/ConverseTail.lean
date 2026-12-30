/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.ConverseTail

/-! # Tests for the cutoff and its Mellin integral -/

namespace MetaMathlibExt.Robin

example : cutError 2 = 0 := Set.indicator_of_notMem (lt_irrefl _) _

example {x : ℝ} (hx : 2 < x) : cutError x = primeError x :=
  Set.indicator_of_mem hx _

example {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ (tailMellin cutError) s := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  exact (hasDerivAt_tailMellin measurable_cutError (integrable_cutError ha) ha').differentiableAt

example (h : ∀ n : ℕ, 5040 < n → (ArithmeticFunction.sigma 1 n : ℝ) <
    Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → 0 ≤ C * x ^ (-(1 / 2 : ℝ)) - cutError x := by
  obtain ⟨C, _, hC⟩ := majorant_of_robin h
  exact ⟨C, fun x hx => sub_nonneg.mpr (hC x hx)⟩

end MetaMathlibExt.Robin
