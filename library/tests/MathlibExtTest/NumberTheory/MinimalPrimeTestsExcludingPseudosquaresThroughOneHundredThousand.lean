/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinimalPrimeTestsExcludingPseudosquaresThroughOneHundredThousand
meta import MathlibExt.NumberTheory.MinimalPrimeTestsExcludingPseudosquaresThroughOneHundredThousand

import Mathlib

open MetaMathlibExt

example :=
  minimal_prime_tests_excluding_pseudosquares_through_one_hundred_thousand.2.1 5

open MetaMathlibExt.PseudosquareTests in
#guard q 10 = 37 && height 5 = 100000 && sizeS 5 = 8 && numS 5 = 6 && (opts 1).card = 6
