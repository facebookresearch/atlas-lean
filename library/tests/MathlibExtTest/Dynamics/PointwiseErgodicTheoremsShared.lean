/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PointwiseErgodicTheoremsShared

import Mathlib.Tactic

/-! Boundary cases of the bilinear polynomial ergodic averages. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.PointwiseErgodicTheoremsShared

open Polynomial
open MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted.PointwiseErgodicTheorems

variable {α : Type*} [MeasurableSpace α] (T : α ≃ᵐ α) (P Q : ℤ[X]) (f g : α → ℂ) (x : α)

-- The average is `0` below `N = 1`.
example : A T 0 P Q f g x = 0 := by simp [A]

example : A T (1 / 2) P Q f g x = 0 := by
  have h : Nat.floor (1 / 2 : NNReal) = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  rw [A, h]
  simp

-- For `N = 1` it is the single product at `n = 1`.
example : A T 1 X (X ^ 2) f g x = f (T x) * g (T x) := by
  simp [A]

-- Real `N` are rounded down, and negative exponents are powers of the inverse.
example : A T (5 / 2) X (-X) f g x =
    (2 : ℂ)⁻¹ * (f (T x) * g (T.symm x) + f (T (T x)) * g (T.symm (T.symm x))) := by
  have h : Nat.floor (5 / 2 : NNReal) = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num [div_le_iff₀, le_div_iff₀, div_lt_iff₀]
  have h2 : Finset.Icc 1 2 = {1, 2} := by decide
  simp [A, h, h2, zpow_neg, pow_two]
  rfl

end MathlibExtTest.Dynamics.PointwiseErgodicTheoremsShared
