/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.MissingSumsetIntervals

/-! # A nonzero missing interval with attainable neighboring sizes -/

namespace MathlibExtTest.MissingSumsetIntervals

open MetaMathlibExt
open scoped Pointwise

-- For h = 6 and k = 5 the last permitted index is ℓ = 2. The entire
-- interval [38, 39] is excluded even for sets in the integer plane.
example (A : Finset (ℤ × ℤ)) (size : A.card = 5) :
    (6 • A).card ∉ Set.Icc 38 39 := by
  exact card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree 6 5 2 (by decide) A size

-- Neither endpoint can be extended: five-element sets already attain 37 and 40 in ℤ.
example : (6 • ({0, 1, 2, 5, 6} : Finset ℤ)).card = 37 ∧
    (6 • ({0, 1, 2, 3, 7} : Finset ℤ)).card = 40 := by decide +kernel

end MathlibExtTest.MissingSumsetIntervals
