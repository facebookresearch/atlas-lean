/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductResamplingInfluence
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {A : Type} [Fintype A] (π : A → ℝ) (pos : ∀ a, 0 < π a) (p : ∑ a, π a = 1)
    (n : ℕ) (f : (Fin n → A) → A → ℝ) (s : ∀ x a, f x a = 1 ∨ f x a = -1) :=
  ((product_resampling_influence π pos p n f).2 s).2
