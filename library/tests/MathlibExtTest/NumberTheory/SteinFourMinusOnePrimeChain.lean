/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SteinFourMinusOnePrimeChain

open MetaMathlibExt

example : (4 * [3, 7, 83, 6971].prod - 1).primeFactorsList = [61, 796751] :=
  (stein_four_minus_one_prime_chain _ _ 796751 (by decide +kernel)).1
