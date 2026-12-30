/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Exponents

/-! # Allowed and excluded exponents -/

namespace MetaMathlibExt.OddPerfectSupport

example : allowed false 13 5 = false := by decide
example : allowed false 7 2 = false := by decide
example : raise false 7 13 = 16 := by decide
example : raise true 13 1 ≤ 10 := by
  apply raise_le (by decide) (by decide)

example {n e : ℕ} (h : Candidate n e) (hp : 5 ∈ n.primeFactors) :
    Even (n.factorization 5) :=
  h.even_of_mod hp (by decide)

end MetaMathlibExt.OddPerfectSupport
