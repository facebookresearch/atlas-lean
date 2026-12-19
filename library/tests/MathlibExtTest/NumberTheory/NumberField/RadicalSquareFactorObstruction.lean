/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.RadicalSquareFactorObstruction

open MathlibExt.NumberTheory

example {K : Type*} [Field K] [CharZero K] {α : K} (h : α ^ 3 = 12)
    (hd : (minpoly ℚ α).natDegree = 3) : IsIntegral ℤ (α ^ 2 / 2) ∧
      α ^ 2 / 2 ∉ Algebra.adjoin ℤ {α} :=
  radical_square_factor_missing_integer (by decide : 2 ≤ 3) Nat.prime_two
    (a := 12) (by simpa using h) hd (by decide)

#print axioms radical_square_factor_missing_integer
