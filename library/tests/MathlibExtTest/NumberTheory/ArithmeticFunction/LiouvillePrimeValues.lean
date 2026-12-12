/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.LiouvillePrimeValues

open ArithmeticFunction

example {f : ArithmeticFunction ℤ} (hf : f.IsCompletelyMultiplicative) (h : f 1 = 1)
    (hp : ∀ p : ℕ, p.Prime → f p = -1) : f 12 = liouville 12 := by
  rw [(eq_liouville_iff_prime_values hf h).mpr hp]
