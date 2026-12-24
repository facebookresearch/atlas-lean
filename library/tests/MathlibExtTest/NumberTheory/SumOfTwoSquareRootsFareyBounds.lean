/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumOfTwoSquareRootsFareyBounds
meta import MathlibExt.NumberTheory.SumOfTwoSquareRootsFareyBounds

#print axioms MetaMathlibExt.best_rational_approximations_to_the_sum_of_two_square_roots

open MetaMathlibExt.FriendlyRadicals

-- The integer part and the first large quotients.
#guard digit 0 == 3 && digit 1 == 6 && digit 9 == 38 && digit 10 == 43
#guard cap 0 == 100 && cap 1 == 10000
-- The nearest fractions under the first two caps.
#guard near 0 == 129 / 41 && near 1 == 10949 / 3480
#guard decimalNumerator % 10 ^ 4 == 5124
