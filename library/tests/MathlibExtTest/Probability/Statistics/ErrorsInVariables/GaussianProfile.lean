/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ErrorsInVariables.GaussianProfile
import Mathlib.Tactic.NormNum

open ErrorsInVariables

-- Unequal variances and a nonzero residual distinguish the signed score from its negative.
example : profileLogTerm 2 5 4 9 3 = -1 / 90 := by norm_num [profileLogTerm]

example : profileScoreTerm 2 5 4 9 3 = -26 / 675 := by norm_num [profileScoreTerm]

-- At the fitted latent coordinate, the original Gaussian criterion realizes the bound.
example : -(1 / 2 : ℝ) * ((2 - 26 / 15) ^ 2 / 4 + (5 - 3 * (26 / 15)) ^ 2 / 9) =
    profileLogTerm 2 5 4 9 3 := by norm_num [profileLogTerm]

-- Independent symmetric errors of sizes 2 and 3 around (2, 6) give four equally likely pairs.
-- Pairing only the low-low and high-high observations keeps the variances but destroys centering.
example : (profileScoreTerm 0 3 4 9 3 + profileScoreTerm 0 9 4 9 3 +
    profileScoreTerm 4 3 4 9 3 + profileScoreTerm 4 9 4 9 3) / 4 = 0 ∧
    (profileScoreTerm 0 3 4 9 3 + profileScoreTerm 4 9 4 9 3) / 2 = -2 / 25 := by
  norm_num [profileScoreTerm]

-- Zero exposure variance is a well-defined boundary of the profile formula.
example (x y v b : ℝ) : profileLogTerm x y 0 v b = -(1 / 2 : ℝ) * ((y - b * x) ^ 2 / v) := by
  simp [profileLogTerm]
