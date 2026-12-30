/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BigOperators.ProductWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

-- A centered function of one draw has weighted sum `0` when the weights add up to `1`.
example {T : Type*} [Fintype T] (π : T → ℝ) (hπ : ∑ u, π u = 1) (f : T → ℝ) {n : ℕ}
    (i : Fin n) : ∑ y : Fin n → T, (∏ k, π (y k)) * (f (y i) - ∑ u, π u * f u) = 0 :=
  MetaMathlibExt.sum_prod_mul_eq_zero_of_sum_mul_eq_zero π i (fun u _ ↦ f u - ∑ v, π v * f v)
    (fun _ ↦ by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ, one_mul, sub_self])
    (fun _ _ _ _ ↦ rfl)

-- The factor may depend on the other draws: here on the draw `1`, with the draw `0` centered.
example (π : Bool → ℝ) (hπ : π true = π false) (g : Bool → ℝ) :
    ∑ y : Fin 2 → Bool, (∏ k, π (y k)) * ((if y 0 then 1 else -1) * g (y 1)) = 0 :=
  MetaMathlibExt.sum_prod_mul_eq_zero_of_sum_mul_eq_zero π 0
    (fun u y ↦ (if u then 1 else -1) * g (y 1)) (fun z ↦ by simp [hπ])
    (fun u y z h ↦ by simp only [h 1 (by decide)])
