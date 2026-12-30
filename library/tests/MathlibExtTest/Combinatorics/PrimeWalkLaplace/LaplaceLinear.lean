/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceLinear

/-!
# A short sequence at the first index
-/

open MathlibExt.Combinatorics.PrimeWalk Finset Filter

example : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ,
    ‖∑ n ∈ range N, (rho 1 n : ℂ) * (if n = 1 then (1 : ℝ) else 0) * (-1 : ℂ) ^ n‖ ≤
      X ^ 4 := by
  filter_upwards [short_linear, eventually_ge_atTop (1 : ℝ)] with X h hx
  refine h (by simp) le_rfl (a := fun n => if n = 1 then 1 else 0) ?_ ?_
  · intro n
    left
    by_cases hn : n = 1 <;> simp [hn]
  intro n hn
  simp at hn
  simpa [hn] using one_le_pow₀ (n := 512) hx
