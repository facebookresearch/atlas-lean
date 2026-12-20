/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.JuntaCovarianceTests

open BooleanCube Finset
open scoped BigOperators

-- At epsilon zero every sign-valued junta in the stated range has exactly zero covariance.
example {n k : ℕ} (f h : BoolCube n → ℝ)
    (reg : ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ k → |boolFourierCoeff n f S| ≤ 0)
    (sign : ∀ x, h x = 1 ∨ h x = -1) (J : Finset (Fin n)) (le : J.card ≤ k)
    (dep : ∀ x y, (∀ i ∈ J, x i = y i) → h x = h y) :
    (𝔼 x, f x * h x) = (𝔼 x, f x) * 𝔼 x, h x := by
  have b := (regularity_junta_covariance f k (le_refl (0 : ℝ))).2.1 reg h ⟨sign,J,le,dep⟩
  exact sub_eq_zero.mp (by simpa using b)
