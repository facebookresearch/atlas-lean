/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.InverseWeight

/-! # Tests for the weight on monic polynomials -/

open Polynomial MetaMathlibExt.Kloosterman

variable {K : Type*} [Field K] [DecidableEq K] (ψ : AddChar K ℂ) (a b : K)

-- Multiplying by X kills the weight even when the second factor is constant.
example : weight ψ a b (X * 1) = 0 := by
  rw [weight_mul ψ a b monic_X monic_one, weight_one]
  simp [weight]

-- The extension formula includes the origin with weight zero.
example : weight ψ a b (minpoly K (0 : K)) ^ (Module.finrank K K /
    (minpoly K (0 : K)).natDegree) = 0 := by
  rw [weight_minpoly_pow, ite_eq_left rfl]

-- The inverse trace contribution need not vanish.
example (x : K) (hx : x ≠ 0) :
    weight ψ a b (minpoly K x) ^ (Module.finrank K K / (minpoly K x).natDegree) =
      ψ (Algebra.trace K K (a * x + b * x⁻¹)) := by
  rw [weight_minpoly_pow, ite_eq_right hx]
  rfl
