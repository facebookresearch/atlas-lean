/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OccupancyAsymptotics
import Mathlib.Tactic.NormNum

/-! # Values of the occupancy helpers at small arguments -/

open MathlibExt.Probability.OccupancyAsymptotics

namespace MathlibExtTest.Probability.OccupancyAsymptotics

-- binomInvCoeff a i is binom(i, a) times (-1)^(i - a).
example : binomInvCoeff 1 3 = 3 := by norm_num [binomInvCoeff]

example : binomInvCoeff 2 3 = -3 := by norm_num [binomInvCoeff]

-- expTerm x j is x^j / j!.
example : expTerm 2 3 = 4 / 3 := by norm_num [expTerm, Nat.factorial]

-- poissonWeight u a is e^(-u) u^a / a!, the Poisson weight.
example : poissonWeight 0 0 = 1 := by simp [poissonWeight, expTerm]

example : poissonWeight 0 1 = 0 := by simp [poissonWeight, expTerm]

-- missingMoment n t j is binom(n, j) ((n - j) / n)^t.
example : missingMoment 2 1 1 = 1 := by norm_num [missingMoment]

example : missingMoment 3 2 1 = 4 / 3 := by norm_num [missingMoment]

-- missingAtomTerm n t m j is missingMoment n t j * binomInvCoeff m j.
example : missingAtomTerm 2 1 1 1 = 1 := by
  norm_num [missingAtomTerm, missingMoment, binomInvCoeff]

-- centeredCoverTime n t is t / n - log n.
example : centeredCoverTime 1 3 = 3 := by norm_num [centeredCoverTime]

end MathlibExtTest.Probability.OccupancyAsymptotics
