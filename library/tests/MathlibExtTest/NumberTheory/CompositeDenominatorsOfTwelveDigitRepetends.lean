/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompositeDenominatorsOfTwelveDigitRepetends
meta import MathlibExt.NumberTheory.CompositeDenominatorsOfTwelveDigitRepetends

#print axioms MetaMathlibExt.twelve_digit_decimal_periods_and_complementary_half_periods

open MetaMathlibExt.SteinRepetends

#guard repunit = 999999999999
#guard block 1 9901 = 100999899
-- The halves of the block of 1/9901 are complementary, those of 1/707 are not.
#guard block 1 9901 / radix + block 1 9901 % radix = radix - 1
#guard block 1 707 / radix + block 1 707 % radix ≠ radix - 1
#guard denoms.card = 186
#guard 707 ∈ denoms
