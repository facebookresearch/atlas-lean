/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AperyCompanionDenominatorsThroughOneHundred
meta import MathlibExt.NumberTheory.AperyCompanionDenominatorsThroughOneHundred

open MetaMathlibExt.ZagierCompanion

-- The first terms of `a`, as printed in the source.
#guard [a 0, a 1, a 2, a 3] = [1, 5, 73, 1445]
-- The companion at small indices, its denominator and `D`.
#guard c 2 = 117 / 8
#guard denom 2 = 8 ∧ D 2 ^ 3 = 8
#guard next 1 0 1 = 117 / 8

#print axioms MetaMathlibExt.sharp_denominator_cutoffs_for_the_apery_companion_through_one_hundred
