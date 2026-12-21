/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.AnscombeQuartet

/-! # Tests for Anscombe's quartet

Corollaries of `WantedExt.ComputerScience.AnscombeQuartet.anscombeQuartet` on concrete
instances: summary bounds for each of the four sets, one pairwise cloud distinction,
and one concrete instance of each of the four geometric predicates.
-/

namespace MathlibExtTest.ComputerScience.AnscombeQuartet

open WantedExt.ComputerScience.AnscombeQuartet
open MathlibExt.Probability.Causality (popMean popVar)

/-- Set I predictors have mean nine. -/
example : popMean (x 0) = 9 := (anscombeQuartet.1 0).1

/-- Set II response variance is at most `4.13`. -/
example : popVar (y 1) ≤ 4.13 := (anscombeQuartet.1 1).2.2.2.2.1

/-- Set III correlation is within `3 / 5000` of `0.816`. -/
example : |correlation 2 - 0.816| ≤ 3 / 5000 := (anscombeQuartet.1 2).2.2.2.2.2.2.2.2.1

/-- Set IV slope is within `3 / 10000` of `0.5`. -/
example : |slope 3 - 0.5| ≤ 3 / 10000 := (anscombeQuartet.1 3).2.2.2.2.2.2.1

/-- Sets I and IV have different point clouds. -/
example : Set.range (fun i => (x 0 i, y 0 i)) ≠ Set.range (fun i => (x 3 i, y 3 i)) :=
  anscombeQuartet.2.1 0 3 (by decide)

/-- Set I has two distinct observations with residual at least one. -/
example : ∃ i j, i ≠ j ∧ 1 ≤ linearResidual i ∧ 1 ≤ linearResidual j :=
  (anscombeQuartet.2.2.1).2.1

/-- The set II parabola opens downward. -/
example : (-0.1267 : ℝ) < 0 := (anscombeQuartet.2.2.2.1).1

/-- Set II, observation 4, attains the parabolic-fit tolerance. -/
example : |y 1 4 - (-0.1267 * x 1 4 ^ 2 + 2.7808 * x 1 4 - 5.9955)| ≤ 13 / 5000 :=
  (anscombeQuartet.2.2.2.1).2 4

/-- The set III outlier is the point `(13, 12.74)`. -/
example : x 2 2 = 13 ∧ y 2 2 = 12.74 :=
  ⟨(anscombeQuartet.2.2.2.2.1).2.1, (anscombeQuartet.2.2.2.2.1).2.2.1⟩

/-- The set IV leverage-one point has leverage one. -/
example : leverage 3 7 = 1 := (anscombeQuartet.2.2.2.2.2).2.2.2

end MathlibExtTest.ComputerScience.AnscombeQuartet
