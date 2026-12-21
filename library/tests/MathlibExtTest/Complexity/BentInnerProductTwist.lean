/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BentInnerProductTwist

open BooleanCube Finset
open scoped BigOperators

-- The empty twist is the ordinary binary inner-product sign.
example {n : ℕ} (S T : Finset (Fin n)) :
    |𝔼 Y, 𝔼 x, cubeChi n Y x * (cubeChi n S x * cubeChi n T (fun i => decide (i ∉ Y)))| =
      1/2^n := by simpa using (bent_inner_product_twist (fun _ => 1) (fun _ => Or.inl rfl) S T).2
