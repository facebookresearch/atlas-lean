/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PrevalenceAdjustedKappa
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the prevalence-adjusted kappa

The table with rows $(17/20, 1/20)$ and $(1/20, 1/20)$ has observed agreement $9/10$ and
prevalence-adjusted agreement $4/5$, but an unequal prevalence ($PI = 4/5$) brings kappa down to
$4/9$. The table with rows $(1/4, 9/20)$ and $(1/20, 1/4)$ has prevalence-adjusted agreement $0$ and
a bias ($BI = 2/5$) that brings kappa up to $4/29$. The table with rows $(1/2, 1/5)$ and $(0, 3/10)$
has $|BI| = |PI| = 1/5$ and kappa equal to the prevalence-adjusted agreement $3/5$. No example
assumes a hypothesis.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

namespace DomainsTest.Biology.StatisticalGenetics.PrevalenceAdjustedKappa

/-- A rare second category. -/
noncomputable def rare : Fin 2 → Fin 2 → ℝ := ![![17 / 20, 1 / 20], ![1 / 20, 1 / 20]]

/-- An unequal prevalence: kappa `4/9` below the prevalence-adjusted agreement `4/5`. -/
example : kappa rare = 4 / 9 ∧ pabak rare = 4 / 5 := by
  constructor
  · simp [kappa, observed, chance, rowMargin, colMargin, rare, Fin.sum_univ_two]
    norm_num
  · simp [pabak, observed, rare, Fin.sum_univ_two]
    norm_num

/-- Raters with opposite leanings. -/
noncomputable def biased : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 9 / 20], ![1 / 20, 1 / 4]]

/-- A bias: kappa `4/29` above the prevalence-adjusted agreement `0`. -/
example : kappa biased = 4 / 29 ∧ pabak biased = 0 := by
  constructor
  · simp [kappa, observed, chance, rowMargin, colMargin, biased, Fin.sum_univ_two]
    norm_num
  · simp [pabak, observed, biased, Fin.sum_univ_two]
    norm_num

/-- Equal indices in absolute value. -/
noncomputable def balanced : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 5], ![0, 3 / 10]]

/-- With `|BI| = |PI|`, kappa equals the prevalence-adjusted agreement `3/5`. -/
example : kappa balanced = 3 / 5 ∧ pabak balanced = 3 / 5 := by
  constructor
  · simp [kappa, observed, chance, rowMargin, colMargin, balanced, Fin.sum_univ_two]
    norm_num
  · simp [pabak, observed, balanced, Fin.sum_univ_two]
    norm_num

end DomainsTest.Biology.StatisticalGenetics.PrevalenceAdjustedKappa
