/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.PeriodicMultiplicativeValues

open ArithmeticFunction

example {K : Type*} [Field K] {f : ArithmeticFunction K} (hf : f.IsCompletelyMultiplicative)
    (hp : ∀ m > 0, f (m+3) = f m) (n : ℕ) (hn : f n ≠ 0) : (f n)^6 = 1 :=
  hf.pow_factorial_of_periodic (by decide : 0 < 3) hp n hn
