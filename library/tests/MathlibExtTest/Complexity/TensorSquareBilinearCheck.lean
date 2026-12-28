/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TensorSquareBilinearCheck

open MathlibExt.Complexity.HadamardTesting Finset
open scoped BigOperators

open Matrix
open scoped Matrix

-- A nonzero claimed matrix for the zero vector is caught with probability at least one quarter.
example {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (h : M ≠ 0) :
    1 / 4 ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 y : Fin n → ZMod 2,
      if y ⬝ᵥ (M *ᵥ x) ≠ 0 then (1 : ℝ) else 0 := by
  simpa using (tensor_square_test (0 : Fin n → ZMod 2) M).2 (by simpa using h)
