/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.BurgessCentral

open Filter Finset DirichletCharacter
open MathlibExt.NumberTheory.DirichletSubconvexity

-- Intervals need not start at 1 or have a length bounded by the conductor.
example : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ (H : ℕ) (x : ZMod q),
      ‖∑ i ∈ range H, χ (x + i)‖ ≤ 2 * (q : ℝ) ^ (1 / 5 : ℝ) * Real.sqrt H := by
  simpa only [show (3 : ℝ) / 16 + 1 / 80 = 1 / 5 by norm_num] using
    eventually_burgess (by norm_num : (0 : ℝ) < 1 / 80)

example : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ‖χ.LFunction (1 / 2)‖ ≤ 3 * (q : ℝ) ^ (1 / 5 : ℝ) := by
  simpa only [show (3 : ℝ) / 16 + 1 / 80 = 1 / 5 by norm_num] using
    eventually_burgess_central (by norm_num : (0 : ℝ) < 1 / 80)

-- The exact admissibility predicate quantifies over all positive levels.
example : IsDirichletSubconvexityExponent ((3 : ℝ) / 16) :=
  burgessThreeSixteenths_admissible
