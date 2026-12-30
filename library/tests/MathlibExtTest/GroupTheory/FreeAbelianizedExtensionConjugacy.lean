/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeAbelianizedExtensionConjugacy

/-! A quotient with solvable word problem whose free abelianized extension has unsolvable conjugacy
problem. -/

open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted

example : ∃ (n : ℕ) (R : Subgroup (FreeGroup (Fin n))),
    R.Normal ∧ WordProblemSolvable R ∧ ¬ ConjugacyProblemSolvable ⁅R, R⁆ := by
  by_contra h
  apply metabelianizationWordProblemSolvesConjugacy_refuted
  intro n R hn hr hw
  by_contra hc
  exact h ⟨n, R, hn, (wordProblemIffMetabelianization_holds n R hn hr).mpr hw, hc⟩
