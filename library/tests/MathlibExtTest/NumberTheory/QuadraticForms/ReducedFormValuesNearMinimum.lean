/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesNearMinimum

/-!
# The values of a reduced form just above its minimum: API checks
-/

@[expose] public section

open MetaMathlibExt Real

/-- For `x² + y²` (`ε = 0`, `γ = 1`) at `y = 2`, the sum is at most `3π/4`; it equals `1`. -/
example :
    ∑' k : ℕ, ∑' m : ℤ,
        max (2 - ((m : ℝ) ^ 2 + 0 * m * ((k : ℝ) + 1) + 1 * ((k : ℝ) + 1) ^ 2)) 0 ≤
      π / (2 * √(4 * 1 - 0 ^ 2)) * (2 ^ 2 - (4 * 1 - 0 ^ 2) / 4) :=
  tsum_tsum_max_sub_le_of_le_add_two le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)

#check @tsum_tsum_max_sub_le_of_le_add_two
