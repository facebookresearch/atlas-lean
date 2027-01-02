/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedOverpartitionsDissectionsPedNineEighteenCongruencesModSixteen

/-! Concrete instances of the `[9, 18]`-overpartition congruences. -/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.NumberTheory
namespace PedOverpartitionsDissectionsPedNineEighteenCongruencesModSixteen

example : pedNineEighteen 505744 ≡ coeff 1 (8 * qEulerProduct 1 ^ 13) [ZMOD 16] := by
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 1).1

example : pedNineEighteen 15924094 ≡ 0 [ZMOD 16] := by
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 1).2.1 4 (by decide)

example : pedNineEighteen 776932 ≡ coeff 1 (8 * qEulerProduct 1 ^ 5) [ZMOD 16] := by
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 1).2.2.1

example : pedNineEighteen 60573886 ≡ 0 [ZMOD 16] := by
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 1).2.2.2.1 6 (by decide)

example : pedNineEighteen 13669 ≡ 4 [ZMOD 8] := by
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 1).2.2.2.2.1 ⟨1, by decide⟩

example : pedNineEighteen 39913 ≡ 0 [ZMOD 8] := by
  have h : ¬ ∃ m : ℤ, 2 * (3 : ℤ) = m * (3 * m - 1) := by
    rintro ⟨m, hm⟩
    have hsq : (6 * m - 1) ^ 2 = 73 := by linarith [show
      (6 * m - 1) ^ 2 = 12 * (m * (3 * m - 1)) + 1 by ring]
    rcases le_or_gt m 1 with hm' | hm'
    · have hbound : -1 ≤ m := by
        by_contra h
        have hm'' : m ≤ -2 := by omega
        nlinarith [sq_nonneg (m + 2)]
      interval_cases m <;> norm_num at hsq
    · have hm'' : 2 ≤ m := by omega
      nlinarith [sq_nonneg (m - 2)]
  simpa using (pedNineEighteen_congruences_mod_sixteen 1 1 1 3).2.2.2.2.2 h

end PedOverpartitionsDissectionsPedNineEighteenCongruencesModSixteen
end MathlibExtTest.NumberTheory
