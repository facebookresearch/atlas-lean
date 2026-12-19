/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticFunctionConstantLinearFormDecomposition

open MetaMathlibExt

example {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h₂ : Function.Bijective (fun b : B ↦ b + b)) (f : A →+ B) :
    ∃! t : B × (A →+ B) × QuadraticMap ℤ A B, ∀ x, f x = t.1 + t.2.1 x + t.2.2 x := by
  apply quadratic_function_constant_linear_form_decomposition A B h₂ f 0
  intro x y; simp
