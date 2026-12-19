/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductFourierProjection
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (p : A → Set.Ioc (0 : ℝ) 1)
    (b : B → A → ℝ) (o : B) (ho : ∀ a, b o a = 1)
    (orth : ∀ i j, (∑ a, (p a:ℝ)*b i a*b j a) = if i=j then 1 else 0)
    (basis : Module.Basis (Fin 3 → B) ℝ ((Fin 3 → A) → ℝ))
    (pb : ∀ v x, basis v x = ∏ i, b (v i) (x i)) (f : (Fin 3 → A) → ℝ) (x : Fin 3 → A) :=
  product_fourier_projection p b o ho orth 3 basis pb f {0, 2} x
