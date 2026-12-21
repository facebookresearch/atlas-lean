/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellTwicePrimeSignedTwo

open MetaMathlibExt

example : ∃ a b : ℤ, a ^ 2 - 14 * b ^ 2 = 2 :=
  (pell_twice_prime_signed_two (p := 7) (by decide) (by decide)).1.mpr (by decide)
