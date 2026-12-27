/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExactSupportComponents
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    (p : A → Set.Ioc (0 : ℝ) 1) (o : B) (φ : B → A → ℝ) (unit : ∀ a, φ o a = 1)
    (center : ∀ j, j ≠ o → (∑ a, (p a : ℝ) * φ j a) = 0)
    (F : Module.Basis (Fin 2 → B) ℝ ((Fin 2 → A) → ℝ))
    (tensor : ∀ v x, F v x = ∏ i, φ (v i) (x i))
    (coef : ∀ g v, F.repr g v = ∑ x : Fin 2 → A, (∏ i, (p (x i) : ℝ)) * (g x * F v x))
    (f : (Fin 2 → A) → ℝ) (u : Finset (Fin 2) → (Fin 2 → A) → ℝ)
    (split : ∀ x, f x = ∑ S, u S x) (h : ∀ S i, i ∉ S → ∀ x a, u S (Function.update x i a) = u S x)
    (z : ∀ S i, i ∈ S → ∀ x, (∑ a, (p a : ℝ) * u S (Function.update x i a)) = 0) (x : Fin 2 → A) :=
  exact_support_components 2 p o φ unit center F tensor coef f u split h z {1} x
