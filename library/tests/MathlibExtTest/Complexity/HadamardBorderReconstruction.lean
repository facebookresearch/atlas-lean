/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HadamardBorderReconstruction
import Mathlib.Tactic.NormNum

open MathlibExt.LinearAlgebra Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (H : I → I → ℝ)
    (sign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (ortho : ∀ k j, (∑ t, H t k * H t j) = if k = j then (Fintype.card I : ℝ) else 0)
    (i j : I) (x : I → ℝ) (hx : x j = 0) (h : ∀ t, t ≠ i → (∑ l, H t l * x l) = 0) :
    x = 0 := by
  funext k
  have inv := (hadamard_border_reconstruction H sign ortho i j x hx).2.1 k
  rw [inv]; apply sum_eq_zero; intro t ht; dsimp only; rw [h t (ne_of_mem_erase ht),mul_zero]
