/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CubicSplittingAndEtaCoefficientsThroughSixHundred
public meta import MathlibExt.NumberTheory.CubicSplittingAndEtaCoefficientsThroughSixHundred

open MetaMathlibExt.PersiflageEta

-- `form false 1 1 = 1 + 1 + 6` and `form true 1 1 = 2 + 1 + 3`.
#guard form false 1 1 == 8
#guard form true 1 1 == 6
-- Roots of `X^3 - X + 1`: none mod 2, one mod 5, a double and a simple root mod 23
-- (two distinct roots), and three mod 59.
#guard (cubic 2).card == 0
#guard (cubic 5).card == 1
#guard (cubic 23).card == 2
#guard (cubic 59).card == 3
-- The tables of the main theorem.
#guard types 2 == (2, 4, 0)
#guard counts 0 == 55
#guard first 3 == 23

#print axioms MetaMathlibExt.cubic_splitting_and_level_twenty_three_eta_coefficients_through_six_hundred
