/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductInteractionRowNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι] [DecidableEq Ω]
    (p : ι → Ω → ℝ) (hp : ∀ i a, 0 ≤ p i a) (unit : ∀ i, (∑ a, p i a) = 1)
    (i : ι) (x : ι → Ω) (heavy : 1/2 ≤ p i (x i)) :
    ∑ y : ι → Ω, |∏ j, if j=i then (if x j=y j then 1 else 0)-p j (y j) else p j (y j)| ≤ 1 := by
  have e := (product_interaction_row_norm p hp unit {i} x).1
  simp only [mem_singleton,prod_singleton] at e
  linarith only [e,heavy]
