/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplacePeriodicTail

/-!
# First differences and the zeroth character moment
-/

open MathlibExt.Combinatorics.PrimeWalk Filter

example (s : ℝ) (hs : 0 < s) (n : ℕ) :
    weight s 1 1 n = 1 / (n : ℝ) ^ s - 1 / (n : ℝ) ^ (s + 1) := by
  simpa [weight] using weight_succ hs zero_le_one 0 n

example (n : ℕ) : weight 2 0 3 n = 0 := by simp [weight]

example : ∀ᶠ X : ℝ in atTop, ∀ (χ : DirichletCharacter ℂ 5), χ ≠ 1 →
    ∀ s : ℝ, 1 < s → ‖LSeries (fun n : ℕ => χ n) s‖ ≤ X := by
  filter_upwards [periodic_moment_bound 0 0 0, eventually_ge_atTop (5 : ℝ)] with X h hX
  intro χ hχ s hs
  have hq : ((5 : ℕ) : ℝ) ≤ X ^ 512 := by
    exact le_trans (by simpa using hX : ((5 : ℕ) : ℝ) ≤ X)
      (le_self_pow₀ (by linarith) (by decide))
  simpa [moment_zero (lt_trans zero_lt_one hs)] using
    h χ hχ hq hs (le_refl (0 : ℝ)) (by simp)
