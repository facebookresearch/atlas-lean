/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogram.LastPartialQuotient

/-! # Tests for the last partial quotient of `n / a` -/

namespace MetaMathlibExt.partialQuotient_last_ge_two

-- `6 / 4 = 3 / 2 = [1; 2]` terminates at `m = 1`; the pair `(4, 6)` is not coprime.
private theorem terminalIndex_six_four :
    IsLeast {k | (GenContFract.of ((6 : ℚ) / 4)).TerminatedAt k} 1 := by
  constructor
  · change (GenContFract.of ((6 : ℚ) / 4)).s.get? 1 = none
    exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · intro k hk
    by_contra! h
    have : ((GenContFract.of ((6 : ℚ) / 4)).s.get? 0).isSome := by decide +kernel
    exact Option.isSome_iff_ne_none.mp this (GenContFract.terminated_stable (by omega : k ≤ 0) hk)

-- `5 / 1 = [5]` terminates at `m = 0`.
private theorem terminalIndex_five_one :
    IsLeast {k | (GenContFract.of ((5 : ℚ) / 1)).TerminatedAt k} 0 :=
  ⟨Option.isNone_iff_eq_none.mp (by decide +kernel), fun _ _ => Nat.zero_le _⟩

-- For a pair that is not coprime the bound still holds, and it is attained: `q_1 = 2` for `6 / 4`.
example : 2 ≤ partialQuotient ((6 : ℚ) / 4) 1 ∧ partialQuotient ((6 : ℚ) / 4) 1 = 2 :=
  ⟨partialQuotient_last_ge_two (a := 4) (n := 6) (by decide) (by decide) terminalIndex_six_four,
    by decide +kernel⟩

-- With `m = 0` the last partial quotient is `q_0 = n / a` itself: here `q_0 = 5`.
example : 2 ≤ partialQuotient ((5 : ℚ) / 1) 0 ∧ partialQuotient ((5 : ℚ) / 1) 0 = 5 :=
  ⟨partialQuotient_last_ge_two (a := 1) (n := 5) (by decide) (by decide) terminalIndex_five_one,
    by decide +kernel⟩

end MetaMathlibExt.partialQuotient_last_ge_two
