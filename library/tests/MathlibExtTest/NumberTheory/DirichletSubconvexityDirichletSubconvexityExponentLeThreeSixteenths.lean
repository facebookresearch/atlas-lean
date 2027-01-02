/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletSubconvexityDirichletSubconvexityExponentLeThreeSixteenths

namespace MathlibExtTest.NumberTheory.DirichletSubconvexityDirichletSubconvexityExponentLeThreeSixteenths

open MathlibExt.NumberTheory.DirichletSubconvexity

-- The exponent lies strictly below the convexity exponent `1/4`.
example : dirichletSubconvexityExponent < ((1 / 4 : ℝ) : EReal) :=
  dirichletSubconvexityExponent_le_threeSixteenths.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

-- Together with nonnegativity, the exponent is a finite extended real number.
example : dirichletSubconvexityExponent ≠ ⊤ ∧ dirichletSubconvexityExponent ≠ ⊥ :=
  ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) dirichletSubconvexityExponent_le_threeSixteenths,
    ne_bot_of_le_ne_bot (by simp) dirichletSubconvexityExponent_nonneg⟩

-- Unfolding the infimum: some admissible exponent lies strictly below `1/5`.
example : ∃ θ : ℝ, IsDirichletSubconvexityExponent θ ∧ θ < 1 / 5 := by
  have h : dirichletSubconvexityExponent < ((1 / 5 : ℝ) : EReal) :=
    dirichletSubconvexityExponent_le_threeSixteenths.trans_lt
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact ⟨θ, hθ, EReal.coe_lt_coe_iff.mp hlt⟩

-- Hence the exponent, as a real number, lies in `[0, 3/16]`.
example : 0 ≤ dirichletSubconvexityExponent.toReal ∧
    dirichletSubconvexityExponent.toReal ≤ 3 / 16 := by
  refine ⟨EReal.toReal_nonneg dirichletSubconvexityExponent_nonneg, ?_⟩
  have h := EReal.toReal_le_toReal dirichletSubconvexityExponent_le_threeSixteenths
    (ne_bot_of_le_ne_bot (by simp) dirichletSubconvexityExponent_nonneg) (EReal.coe_ne_top _)
  simpa using h

end MathlibExtTest.NumberTheory.DirichletSubconvexityDirichletSubconvexityExponentLeThreeSixteenths
