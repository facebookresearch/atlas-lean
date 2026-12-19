/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticNorm223

open MathlibExt.NumberTheory

example : ∃ x y : ℤ, |x ^ 2 - 223 * y ^ 2| = 11 ^ (19 : ℕ) :=
  (norm_223_power_eleven_iff 19).mpr (by decide)

#print axioms norm_223_power_eleven_iff
