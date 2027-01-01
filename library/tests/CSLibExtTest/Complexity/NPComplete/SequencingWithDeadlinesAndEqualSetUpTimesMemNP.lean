/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesMemNP

/-!
# Tests for the equal set-up time check

The membership proof composes memberships: it checks a certificate with the verifier of
SEQUENCING WITH DEADLINES AND SET-UP TIMES, obtained from its membership theorem, alongside the
new raw test of equal set-up times, so no combined verifier exists to run. The tests run the raw
test on real encodings: set-up times that agree pass, one set-up time off by one fails, numerals
are compared by value rather than by their bits, and the decision rejects an encoding with
unequal set-up times and a string that does not decode.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes

open MetaMathlibExt.BitstringEncoding

example : sequencingWithDeadlinesAndEqualSetUpTimesDec ∈ Cslib.Complexity.NP :=
  sequencingWithDeadlinesAndEqualSetUpTimes_mem_NP

-- Three compilers with set-up time `2` each pass.
example : setUpsAgree (bitEncode (([2, 2, 2], [(1, 3, 0), (2, 6, 2)]) :
    SequencingWithDeadlinesAndEqualSetUpTimesInstance)) = true := by
  decide

-- One set-up time off by one fails, wherever it is listed.
example : setUpsAgree (bitEncode (([2, 3, 2], [(1, 3, 0), (2, 6, 2)]) :
    SequencingWithDeadlinesAndEqualSetUpTimesInstance)) = false := by
  decide

example : setUpsAgree (bitEncode (([2, 2, 1], [(1, 3, 0), (2, 6, 2)]) :
    SequencingWithDeadlinesAndEqualSetUpTimesInstance)) = false := by
  decide

-- With no compilers the condition is vacuous.
example : setUpsAgree (bitEncode (([], []) : SequencingWithDeadlinesAndEqualSetUpTimesInstance)) =
    true := by
  decide

-- Two different bit strings that both read as the set-up time `2`, the numeral `01` and the
-- shorter `0`, agree: the test compares values, not bits.
example : setUpsAgree (delimit (delimit [false, true] ++ delimit [false]) ++ []) = true := by
  decide

-- An encoding with unequal set-up times is rejected, feasible or not.
example : sequencingWithDeadlinesAndEqualSetUpTimesDec
    (bitEncode (([1, 2], [(1, 5, 0)]) : SequencingWithDeadlinesAndEqualSetUpTimesInstance)) =
      false := by
  cases hd : sequencingWithDeadlinesAndEqualSetUpTimesDec _ with
  | false => rfl
  | true => exact absurd ((decision_iff _).mp hd).2 (by decide)

-- A string that does not decode is rejected.
example : sequencingWithDeadlinesAndEqualSetUpTimesDec [true] = false := by
  have h : bitDecode (α := SequencingWithDeadlinesAndEqualSetUpTimesInstance) [true] = none := by
    decide
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes
