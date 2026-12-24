/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SeventhPowerPrecisionOfThePureTwentyIndexForm
meta import MathlibExt.NumberTheory.SeventhPowerPrecisionOfThePureTwentyIndexForm

#print axioms MetaMathlibExt.the_cubic_index_form_of_the_cube_root_of_twenty_at_powers_of_seven

section
open MetaMathlibExt.PureTwenty

-- `a * a = 2b` and `a ^ 3 = 20` in the basis `1, a, b`.
#guard times ![0, 1, 0] ![0, 1, 0] 0 = 0 ∧ times ![0, 1, 0] ![0, 1, 0] 1 = 0 ∧
  times ![0, 1, 0] ![0, 1, 0] 2 = 2
#guard power ![0, 1, 0] 3 0 = 20 ∧ power ![0, 1, 0] 3 1 = 0 ∧ power ![0, 1, 0] 3 2 = 0
#guard form (1 : ℤ) 1 = -3
#guard expect 0 = 18 ∧ expect 8 = 0
-- Modulo 7, the residue 0 has 18 pairs and the residue 1 has none.
#guard fibers 0 0 = 18 ∧ fibers 0 1 = 0
end
