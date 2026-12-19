/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowInfluenceParityPredictor

open BooleanCube Finset
open scoped BigOperators

-- The finite bound also excludes an empty frequency witness.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (v : 1 / 2 ≤ boolVariance f) : ∃ S : Finset (Fin n), S.Nonempty ∧
      S.card ≤ ⌈8*boolTotalInfluence f⌉₊ ∧ boolFourierCoeff n f S ≠ 0 := by
  obtain ⟨S,hS,sz,large,_⟩ := low_influence_parity_predictor f hf v
  refine ⟨S,hS,sz,?_⟩; intro zero; simp [zero] at large; exact (not_le_of_gt zero_lt_one) large
