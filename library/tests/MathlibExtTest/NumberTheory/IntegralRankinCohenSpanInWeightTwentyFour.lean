/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralRankinCohenSpanInWeightTwentyFour
meta import MathlibExt.NumberTheory.IntegralRankinCohenSpanInWeightTwentyFour

open MetaMathlibExt.ZagierBrackets

#guard wt 1 2 == 16
#guard inputs 7 == (0, 1, 4, 0, 1)
#guard decide (allowed (inputs 0))
-- A near miss: the weights and order add up to 22, not 24.
#guard !decide (allowed (0, 1, 0, 1, 5))
#guard V 0 == (-465696, -701338176)

-- The theorem reads off the cusp-basis coordinates of a bracket.
example : coords (inputs 0) = V 0 :=
  MetaMathlibExt.the_integral_rankin_cohen_coefficient_lattice_in_weight_twenty_four.2.2.1 0

#print axioms MetaMathlibExt.the_integral_rankin_cohen_coefficient_lattice_in_weight_twenty_four
