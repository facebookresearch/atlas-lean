/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.BinaryChvatalSankoffDancikLowerBoundWanted

/-!
# An eventual lower bound on the expected binary LCS length
-/

namespace CSLibExtTest.Combinatorics.BinaryChvatalSankoffDancikLowerBoundWanted

open MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

example : ∀ᶠ n in Filter.atTop, (77391 : ℝ) / 100000 * n < expectedLCSLength n := by
  have h : (77391 : ℝ) / 100000 < C31a :=
    lt_of_lt_of_le (by norm_num : (77391 : ℝ) / 100000 < 773911 / 1000000)
      dancikLowerBound_wanted
  have ht := tendsto_binaryChvatalSankoffConstant chvatalSankoffLimitExists_holds
  filter_upwards [ht.eventually (lt_mem_nhds h), Filter.eventually_gt_atTop 0] with n hn hn'
  change (77391 : ℝ) / 100000 < normalizedExpectedLCS n at hn
  rw [normalizedExpectedLCS, ite_eq_right hn'.ne'] at hn
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn')).mp hn

end CSLibExtTest.Combinatorics.BinaryChvatalSankoffDancikLowerBoundWanted
