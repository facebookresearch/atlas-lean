/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshBandTwoPointInterpolation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (a b : BoolCube n) (u v : ℝ)
    (sep : |∑ S ∈ F, cubeChi n S a * cubeChi n S b| < (F.card : ℝ)) :
    ∃ f : BoolCube n → ℝ, f a = u ∧ f b = v ∧ ∀ g : BoolCube n → ℝ,
      g a = u → g b = v → (∀ S ∉ F, boolFourierCoeff n g S = 0) →
      (𝔼 x, f x^2) ≤ 𝔼 x, g x^2 := by
  obtain ⟨f,hf,_,opt⟩ := walsh_band_two_point_interpolation F a b u v sep
  refine ⟨f,hf.1,hf.2.1,?_⟩; intro g ha hb hg
  rw [(opt g ⟨ha,hb,hg⟩).1]; apply le_add_of_nonneg_right
  rw [expect_eq_sum_div_two_pow]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (by norm_num) _)
