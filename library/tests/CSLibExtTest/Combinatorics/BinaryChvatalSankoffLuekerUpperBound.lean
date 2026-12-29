/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.BinaryChvatalSankoffLuekerUpperBound

/-! # Tests for the binary LCS upper bound -/

namespace CSLibExtTest.Combinatorics.BinaryChvatalSankoffLuekerUpperBound

open MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

-- Check the exact rational endpoint independently of its presentation in the catalogue.
example : 25000 * C31a ≤ 20657 := by
  have h : C31a ≤ 826280 / 1000000 := luekerUpperBound_wanted
  linarith

-- The limit bound gives an eventual strict bound with any positive slack.
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, normalizedExpectedLCS n < 826280 / 1000000 + ε := by
  have h : C31a < 826280 / 1000000 + ε :=
    lt_of_le_of_lt luekerUpperBound_wanted (lt_add_of_pos_right _ hε)
  exact (tendsto_binaryChvatalSankoffConstant chvatalSankoffLimitExists_holds).eventually
    (gt_mem_nhds h)

end CSLibExtTest.Combinatorics.BinaryChvatalSankoffLuekerUpperBound
