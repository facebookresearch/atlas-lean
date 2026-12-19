/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitPrimesIntegerNormSqrtFive

open MetaMathlibExt

example : ∃ x y : ℤ, 19 = x^2-5*y^2 :=
  split_primes_integer_norm_sqrt_five (p := 19) (by decide) (by decide)
