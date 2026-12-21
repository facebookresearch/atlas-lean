/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranslationClosedFooling

open BooleanCube Finset
open scoped BigOperators

-- Exact fooling is preserved as well; no positive-error assumption is necessary.
example {n : ℕ} (C : Set (BoolCube n → ℝ)) (p q : BoolCube n → ℝ)
    (hC : ∀ f ∈ C, ∀ y, (fun x => f (cubeMul x y)) ∈ C)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (mp : (𝔼 x, p x) = 1) (mq : (𝔼 x, q x) = 1)
    (exactOn : ∀ f ∈ C, (𝔼 x, p x * f x) = 𝔼 x, f x) (f : BoolCube n → ℝ) (hf : f ∈ C) :
    (𝔼 x, boolConv p q x * f x) = 𝔼 x, f x := by
  have good := convolution_fools_translates C p q hC hp hq mp mq (ε := 0)
    (fun g hg => by simp [exactOn g hg])
  apply sub_eq_zero.mp
  simpa using good.2.2 f hf
