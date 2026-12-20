/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductNoiseMultiplier
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : A → Set.Ioc (0 : ℝ) 1) (φ : B → A → ℝ) (o : B) (unit : ∀ t, φ o t = 1)
    (orth : ∀ j k, (∑ t, (p t : ℝ) * φ j t * φ k t) = if j = k then 1 else 0)
    (b : Module.Basis (Fin 2 → B) ℝ ((Fin 2 → A) → ℝ)) (bp : ∀ v x, b v x = ∏ i, φ (v i) (x i))
    (f : (Fin 2 → A) → ℝ) :=
  (product_noise_multiplier 2 p φ o unit orth b bp f ⟨0, by constructor <;> norm_num⟩).2
