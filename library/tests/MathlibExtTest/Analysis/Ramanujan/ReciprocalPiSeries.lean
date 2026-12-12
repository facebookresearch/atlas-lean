/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
import MathlibExt.Analysis.Ramanujan.ReciprocalPiApproximations

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan

example : ramanujan1103Term 0 = 1103 := by norm_num [ramanujan1103Term]

example : ramanujan1103Term 1 = 24 * (1103 + 26390) / (396 : ℝ) ^ 4 := by
  norm_num [ramanujan1103Term, Nat.factorial]

example : Summable ramanujan1103Term := summable_ramanujan1103Term

example : 0 < 9801 / (2 * Real.sqrt 2 * 1103) - Real.pi := ramanujan1103_one_term_error.1

end MathlibExtTest.Analysis.Ramanujan
