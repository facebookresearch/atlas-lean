/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConvergentsOfTheDiscriminantThirteenUnit
meta import MathlibExt.NumberTheory.ConvergentsOfTheDiscriminantThirteenUnit

#print axioms MetaMathlibExt.convergents_at_discriminant_thirteen_and_two_dyadic_norm_cycles

open MetaMathlibExt.SteinThirteen

#guard step ((1, 0) : ℤ × ℤ) = (2, 1)
#guard qnorm ((2, 1) : ℤ × ℤ) = -1
#guard qnorm ((7, 3) : ℤ × ℤ) = 1
#guard powers 2 = (7, 3)
#guard powers 3 = (23, 10)
#guard dataQ 2 = (7, 3)
#guard dataQ 3 = powers 3
#guard reduce 0 (3, 5) = (1, 1)
#guard at128 false 0 = (1, 0)
#guard at128 true 1 = (-2, -1)
