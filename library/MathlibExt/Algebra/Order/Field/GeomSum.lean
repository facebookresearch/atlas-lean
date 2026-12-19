/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bound on geometric sums of inverse powers

For `0 < x < 1` in a linearly ordered field, the sum of the first `n + 1` powers of `x⁻¹` is at
most `x⁻¹ ^ n / (1 - x)`: `∑ i ∈ range (n + 1), x⁻¹ ^ i ≤ (x ^ n * (1 - x))⁻¹`. It follows from
Mathlib's closed form `geom_sum_inv`.

## Main results

* `MathlibExt.geom_sum_inv_le_of_lt_one`: for `0 < x < 1` in a linearly ordered field and every
  `n : ℕ`, `∑ i ∈ range (n + 1), x⁻¹ ^ i ≤ (x ^ n * (1 - x))⁻¹`.
-/

@[expose] public section

open Finset

namespace MathlibExt

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K}

/- For `0 < x < 1` in a linearly ordered field and every `n : ℕ`,
`∑ i ∈ range (n + 1), x⁻¹ ^ i ≤ (x ^ n * (1 - x))⁻¹`. -/
theorem geom_sum_inv_le_of_lt_one (hx : 0 < x) (h'x : x < 1) (n : ℕ) :
    ∑ i ∈ range (n + 1), x⁻¹ ^ i ≤ (x ^ n * (1 - x))⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.2 h'x
  rw [geom_sum_inv h'x.ne hx.ne', pow_succ, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one,
    mul_inv, inv_pow]
  have hxn : 0 < (x ^ n)⁻¹ := inv_pos.2 (pow_pos hx n)
  have : (x - 1)⁻¹ * (x - (x ^ n)⁻¹) = ((x ^ n)⁻¹ - x) * (1 - x)⁻¹ := by
    rw [show x - 1 = -(1 - x) by ring, inv_neg]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 h1x.le)

end MathlibExt
