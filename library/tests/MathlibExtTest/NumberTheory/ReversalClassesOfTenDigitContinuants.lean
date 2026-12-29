/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReversalClassesOfTenDigitContinuants
meta import MathlibExt.NumberTheory.ReversalClassesOfTenDigitContinuants

#print axioms MetaMathlibExt.equal_numerators_of_continued_fractions_with_ten_digits_one_or_two

open MetaMathlibExt.FriendlyContinuants

#guard num [1, 1, 1, 2, 2] == 19
#guard pair [2, 1, 2] == (8, 3)
#guard word 3 5 == [2, 1, 2]
#guard code [2, 1, 2] == 5
#guard canonical 5 20 == 5
#guard classes 5 19 = {3, 5}
