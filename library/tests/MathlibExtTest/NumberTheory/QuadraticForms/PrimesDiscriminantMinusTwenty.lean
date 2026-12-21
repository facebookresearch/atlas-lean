/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.PrimesDiscriminantMinusTwenty

open BinaryQuadraticForm

example : ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 29 :=
  (prime_representations_neg_twenty (p := 29) (by decide)).1.mpr (by decide)

example : (∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = 7) ∧
    ¬ ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = 7 := by
  have h := prime_representations_neg_twenty (p := 7) (by decide)
  exact ⟨h.2.mpr (by decide), h.1.not.mpr (by decide)⟩
