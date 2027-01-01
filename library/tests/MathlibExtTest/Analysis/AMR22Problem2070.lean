/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AMR22Problem2070

/-! # The finite exponent conclusion for an independent pair -/

open MathlibExt.Analysis.AMR22Problem2070Wanted
open MathlibExt.Analysis.ConformalWelding MathlibExt.Analysis.BankLaine

/-- The real axis belongs to the lower coordinate, whose value equals the upper trace. -/
example (x : ℝ) : physical seam (upper, lower) (x, 0) = upper x := by
  rw [physical, ite_eq_right (lt_irrefl _)]
  exact (match_models x).symm

/-- The shift of the real axis stays strictly below it, including on the negative ray. -/
example (x : ℝ) : (shift (x : ℂ)).im = -1 := by
  simp [shift]

example : ∃ H f g : ℂ → ℂ, (¬ ∃ p : Polynomial ℂ, ∀ z, H z = p.eval z) ∧ entireOrder H ≠ ⊤ ∧
    (∀ n : ℕ, entireOrder H ≠ (↑(n : ℝ) : WithTop ℝ)) ∧
    SolvesODE H f ∧ SolvesODE H g ∧ AreLinearlyIndependent f g ∧
    exponentOfConvergence (fun z => f z * g z) ≠ ⊤ := by
  by_contra h
  apply conjecture_refuted
  intro H _ hp ht hn f g _ _ hf hg hi
  by_contra hz
  exact h ⟨H, f, g, hp, ht, hn, hf, hg, hi, hz⟩
