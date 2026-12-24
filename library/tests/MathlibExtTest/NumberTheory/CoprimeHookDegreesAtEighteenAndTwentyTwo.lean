/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoprimeHookDegreesAtEighteenAndTwentyTwo
meta import MathlibExt.NumberTheory.CoprimeHookDegreesAtEighteenAndTwentyTwo

#print axioms MetaMathlibExt.hook_quotients_coprime_to_six_in_weights_eighteen_and_twenty_two

open MetaMathlibExt.MurtyDegrees

#guard parts 4 4 == [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]]
#guard conjugate [3, 1] == [2, 1, 1]
#guard durfee [3, 1] == 1
#guard hookProd [2, 1] == 3
#guard degree [2, 1] == 2
#guard category 35 == 3 && category 6 == 0 && category 4 == 1 && category 9 == 2
