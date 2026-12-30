/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedFivePrimeModFour

/-!
# Level-five prime progressions modulo four

At `p = 7` and `δ = 0`, check the constant coefficient and both endpoints of the
vanishing family.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedFivePrimeModFour

open MetaMathlibExt PowerSeries

local instance instPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma nonsquare : legendreSym 7 (-15) = -1 := by
  apply (legendreSym.eq_neg_one_iff 7).mpr
  change ¬ ∃ x : ZMod 7, (-15 : ZMod 7) = x * x
  decide

example : regularCubicOverlinedCount 5 1992 ≡ -2 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_five_prime_mod_four 7 (by decide) nonsquare
    1 (by decide) 0).1 0
  norm_num [constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 20),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 40)] at h
  exact h

example : regularCubicOverlinedCount 5 2104 ≡ 0 [ZMOD 4] ∧
    regularCubicOverlinedCount 5 2664 ≡ 0 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_five_prime_mod_four 7 (by decide) nonsquare
    1 (by decide) 0).2 0
  exact ⟨h 1 (by decide) (by decide), h 6 (by decide) (by decide)⟩

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedFivePrimeModFour
