/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Sieve

/-! # Primes below the limit and a composite at the endpoint -/

namespace MetaMathlibExt.OddPerfectSupport

example : sieve 13 7 = true := by decide
example : sieve 13 169 = false := by decide
example : Nat.Prime 953 :=
  prime_of_sieve (limit := 31) (by decide) (by decide) (by decide)

end MetaMathlibExt.OddPerfectSupport
