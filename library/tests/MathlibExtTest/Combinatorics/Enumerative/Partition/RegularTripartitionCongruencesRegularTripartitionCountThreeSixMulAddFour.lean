/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountThreeSixMulAddFour

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountThreeSixMulAddFour

open MetaMathlibExt

-- The index `6 · 7 + 4 = 46` of the progression.
example : 6 ∣ regularTripartitionCount 3 46 :=
  regularTripartitionCount_three_six_mul_add_four 7

-- The parity half: every count on the progression is even.
example (n : ℕ) : Even (regularTripartitionCount 3 (6 * n + 4)) :=
  even_iff_two_dvd.mpr ((show 2 ∣ 6 by decide).trans
    (regularTripartitionCount_three_six_mul_add_four n))

-- Residue form on the subprogression `12n + 10 = 6(2n + 1) + 4`.
example (n : ℕ) : regularTripartitionCount 3 (12 * n + 10) % 6 = 0 := by
  have h := regularTripartitionCount_three_six_mul_add_four (2 * n + 1)
  rw [show 6 * (2 * n + 1) + 4 = 12 * n + 10 by omega] at h
  exact Nat.mod_eq_zero_of_dvd h

-- Off the progression the divisibility fails: `T_3(1) = 3`.
example : ¬ 6 ∣ regularTripartitionCount 3 1 := by
  rw [regularTripartitionCount_one 3 (by decide)]
  decide

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountThreeSixMulAddFour
