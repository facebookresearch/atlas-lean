/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FleissKappa
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for Fleiss' kappa

Three raters and two items, each rated $(2, 1)$ over two categories, give $\kappa = -1/2$, the least
value $-1/(n - 1)$. Two unanimous items in different categories give $\kappa = 1$. The items rated
$(3, 0)$ and $(1, 2)$ give $\bar P = 2/3$, $\bar P_e = 5/9$ and $\kappa = 1/4$. No example assumes
a hypothesis.
-/

@[expose] public section

open Domains.Biology.StatisticalGenetics.FleissKappa

namespace DomainsTest.Biology.StatisticalGenetics.FleissKappa

/-- Two items, each rated `(2, 1)` by three raters. -/
def spread : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![2, 1]]

/-- Items that cannot be told apart give the least value `-1/2` for three raters. -/
example : fleissKappa 3 spread = -1 / 2 := by
  simp [fleissKappa, meanAgreement, itemAgreement, fleissChance, categoryShare, spread,
    Fin.sum_univ_two]
  norm_num

/-- Two unanimous items in different categories. -/
def unanimous : Fin 2 → Fin 2 → ℕ := ![![3, 0], ![0, 3]]

/-- Unanimous items give `κ = 1`. -/
example : fleissKappa 3 unanimous = 1 := by
  simp [fleissKappa, meanAgreement, itemAgreement, fleissChance, categoryShare, unanimous,
    Fin.sum_univ_two]
  norm_num

/-- Items rated `(3, 0)` and `(1, 2)`. -/
def mixed : Fin 2 → Fin 2 → ℕ := ![![3, 0], ![1, 2]]

/-- Items rated `(3, 0)` and `(1, 2)` give `κ = 1/4`. -/
example : fleissKappa 3 mixed = 1 / 4 := by
  simp [fleissKappa, meanAgreement, itemAgreement, fleissChance, categoryShare, mixed,
    Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.FleissKappa
