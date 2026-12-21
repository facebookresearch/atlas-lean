/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EmpiricalParityRisk
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) :
    (𝔼 v : Fin 4 → BoolCube 2, 𝔼 x, (f x - ∑ S : Finset (Fin 2),
      (𝔼 j, f (v j) * cubeChi 2 S (v j)) * cubeChi 2 S x)^2) = 3/4 := by
  have H := empirical_parity_risk (m := 4) (by decide) f sg univ
  have norm : ∑ S, boolFourierCoeff 2 f S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have one x : f x^2 = 1 := by rcases sg x with u|u <;> simp [u]
    simp [one]
  simp [norm] at H
  norm_num at H
  exact H
