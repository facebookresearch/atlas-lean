/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ScottPi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for Scott's pi

The `2 × 2` table with rows `(1/4, 1/2)` and `(0, 1/4)` has margins `(3/4, 1/4)` and `(1/4, 3/4)`,
observed agreement `1/2`, `κ = 1/5` and `π = 0`: pi is smaller. The symmetric table with rows
`(3/8, 1/8)` and `(1/8, 3/8)` has equal margins, and `π = κ = 1/2`. The diagonal table with rows
`(1/2, 0)` and `(0, 1/2)` has agreement on every item, and `π = κ = 1`. No example assumes a
hypothesis.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

namespace DomainsTest.Biology.StatisticalGenetics.ScottPi

/-- A table with margins `(3/4, 1/4)` and `(1/4, 3/4)`. -/
noncomputable def unequal : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 1 / 2], ![0, 1 / 4]]

/-- With different margins, Scott's pi `0` is smaller than Cohen's kappa `1/5`. -/
example : scottPi unequal = 0 ∧ kappa unequal = 1 / 5 := by
  constructor <;>
  · simp [scottPi, kappa, scottChance, chance, observed, rowMargin, colMargin, unequal,
      Fin.sum_univ_two]
    norm_num

/-- A symmetric table with equal margins. -/
noncomputable def symmetric : Fin 2 → Fin 2 → ℝ := ![![3 / 8, 1 / 8], ![1 / 8, 3 / 8]]

/-- With equal margins, Scott's pi and Cohen's kappa are both `1/2`. -/
example : scottPi symmetric = 1 / 2 ∧ kappa symmetric = 1 / 2 := by
  constructor <;>
  · simp [scottPi, kappa, scottChance, chance, observed, rowMargin, colMargin, symmetric,
      Fin.sum_univ_two]
    norm_num

/-- A table with agreement on every item. -/
noncomputable def diagonal : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 0], ![0, 1 / 2]]

/-- With agreement on every item, Scott's pi and Cohen's kappa are both `1`. -/
example : scottPi diagonal = 1 ∧ kappa diagonal = 1 := by
  constructor <;>
  · simp [scottPi, kappa, scottChance, chance, observed, rowMargin, colMargin, diagonal,
      Fin.sum_univ_two]
    norm_num

end DomainsTest.Biology.StatisticalGenetics.ScottPi
