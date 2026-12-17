/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BentTableAffineProducts

open BooleanCube Finset
open scoped BigOperators

example {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (f : V → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (flat : ∀ l : V →ₗ[ZMod 2] ZMod 2,
      (𝔼 x, f x * (if l x = 0 then 1 else -1)) ^ 2 = 1 / Fintype.card V)
    (l : V →ₗ[ZMod 2] ZMod 2) := bent_parity_prediction_accuracy f sign flat l 0

#check bent_table_affine_products
