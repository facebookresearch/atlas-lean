/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.UniformLower
import Mathlib.Tactic.NormNum

open Filter MathlibExt.NumberTheory.BoundedTernary

-- A single threshold works for every primitive sign character of level at most n.
example : ∀ᶠ n : ℕ in atTop, ∀ ψ : SignCharacter, ψ.χ.IsPrimitive → ψ.q ≤ n →
    (n : ℝ) ^ (-(1/100) : ℝ) ≤ ψ.L 1 := by
  filter_upwards [SignCharacter.eventually_lower (by norm_num : (0 : ℝ) < 1/100)
    (by norm_num)] with n hn ψ hp h
  exact hn ψ hp (by omega)
