/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025LowerBound

/-!
# Tests for the lower trace bound
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth

example : ((180203 / 100000 : ℝ) : EReal) ≤ schurSiegelSmythConstant :=
  orloskiSardariSmith2025LowerBound_wanted

example : ((9 / 5 : ℝ) : EReal) < schurSiegelSmythConstant :=
  (EReal.coe_lt_coe_iff.mpr (by norm_num : (9 / 5 : ℝ) < 180203 / 100000)).trans_le
    orloskiSardariSmith2025LowerBound_wanted

end MathlibExt.NumberTheory.SchurSiegelSmyth
