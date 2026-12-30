/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedNineEighteenCongruencesModSixtyFour

open MetaMathlibExt PowerSeries

-- The cleared factor has constant coefficient one, so no cancellation is needed at n = 0.
example (α : ℕ) : pedNineEighteen ((3 ^ (4 * α + 3) + 1) / 4) ≡ 12 [ZMOD 64] := by
  simpa (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct, map_ofNat] using
    (pedNineEighteen_congruences_mod_sixtyFour α 0).1

-- At α = 0 the three progressions have different offsets, including the 9n + 3 branch.
example (n : ℕ) :
    pedNineEighteen (243 * n + 142) ≡ pedNineEighteen (27 * n + 16) [ZMOD 64] ∧
    pedNineEighteen (243 * n + 223) ≡ pedNineEighteen (27 * n + 25) [ZMOD 64] ∧
    pedNineEighteen (729 * n + 304) ≡ pedNineEighteen (81 * n + 34) [ZMOD 64] :=
  (pedNineEighteen_congruences_mod_sixtyFour 0 n).2
