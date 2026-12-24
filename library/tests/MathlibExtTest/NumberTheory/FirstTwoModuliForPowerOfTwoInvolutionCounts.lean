/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstTwoModuliForPowerOfTwoInvolutionCounts
meta import MathlibExt.NumberTheory.FirstTwoModuliForPowerOfTwoInvolutionCounts

#print axioms MetaMathlibExt.the_first_two_moduli_with_each_of_twelve_square_root_counts

open MetaMathlibExt.SteinExtrema

-- At least two square roots of one: moduli 3 and 4; at least 2^12: the last pair.
#guard first 0 = 3
#guard second 0 = 4
#guard first 4 = 840
#guard second 4 = 1320
#guard first 11 = 802241960520
#guard second 11 = 957514598040
