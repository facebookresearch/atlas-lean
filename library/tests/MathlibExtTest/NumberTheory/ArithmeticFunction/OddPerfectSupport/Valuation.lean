/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Valuation

/-! # Two sources of factors of five and seventeen -/

namespace MetaMathlibExt.OddPerfectSupport

example : (geom 11 4).factorization 5 = (5 : ℕ).factorization 5 :=
  valuation_one Nat.prime_five le_rfl (by decide) (by decide) 4

example : (geom 101 5).factorization 17 =
    (6 : ℕ).factorization 17 + (102 : ℕ).factorization 17 :=
  valuation_neg (by decide) (by decide) (by decide) (by decide) (by decide)

example : 17 ∣ geom 101 5 := by decide

end MetaMathlibExt.OddPerfectSupport
