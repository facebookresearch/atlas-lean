/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasRobinInequalityOfNotDvd

/-!
# Tests for Robin's inequality with a missing prime

Each example isolates one of the three missing primes.
-/

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasRobinInequalityOfNotDvd

open Real

example : (ArithmeticFunction.sigma 1 5775 : ℝ) <
    exp eulerMascheroniConstant * (5775 : ℕ) * log (log (5775 : ℕ)) :=
  MetaMathlibExt.robin_inequality_of_not_dvd 2 (by decide) 5775 (by decide) (by decide)

example : (ArithmeticFunction.sigma 1 6160 : ℝ) <
    exp eulerMascheroniConstant * (6160 : ℕ) * log (log (6160 : ℕ)) :=
  MetaMathlibExt.robin_inequality_of_not_dvd 3 (by decide) 6160 (by decide) (by decide)

example : (ArithmeticFunction.sigma 1 5544 : ℝ) <
    exp eulerMascheroniConstant * (5544 : ℕ) * log (log (5544 : ℕ)) :=
  MetaMathlibExt.robin_inequality_of_not_dvd 5 (by decide) 5544 (by decide) (by decide)

end MathlibExtTest.NumberTheory.RobinKanekoLagariasRobinInequalityOfNotDvd
