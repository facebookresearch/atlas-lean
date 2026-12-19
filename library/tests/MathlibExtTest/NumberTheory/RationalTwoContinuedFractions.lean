/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalTwoContinuedFractions
import Mathlib.Tactic

open MetaMathlibExt

-- The two expansions really are distinct for every rational, including zero.
example (x : ℚ) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ IsFiniteSimpleExpansion x l₁ ∧
    IsFiniteSimpleExpansion x l₂ := by
  obtain ⟨p, c, H⟩ := finite_simple_expansions_eq_two x
  refine ⟨_, _, ?_, (H _).mpr (Or.inl rfl), (H _).mpr (Or.inr rfl)⟩
  intro he
  have h := congrArg List.length he
  simp at h

example : IsFiniteSimpleExpansion (1 / 3) [0, 2, 1] := by
  norm_num [IsFiniteSimpleExpansion, finiteContFrac]
