/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.KappaAndPrevalence
import Mathlib.Tactic.FinCases

/-!
# Tests for kappa and prevalence

* Two judges of accuracy $9/10$ at the share $1/100$ of positive items agree on $41/50$ of the
  items, with kappa $44/669$.
* Two judges of accuracy $7/10$ at the share $1/2$ agree on $29/50$ of the items, with kappa $4/25$.
* At the share $1/2$, kappa is $(2a - 1)^2$ for every real $a$.
* For two judges that are always right and $0 < \pi < 1$, the table is a probability table with
  chance agreement below $1$ and perfect agreement, so kappa is $1$ by the criterion for perfect
  agreement.
* For two judges that are always right and $\pi = 0$, the chance agreement is $1$ and kappa is
  $0/0 = 0$.
* For two judges of accuracy $1/2$, kappa is $0$ for every real $\pi$.
* A judge that is always right and a judge that always marks positive agree on $99/100$ of the items
  when the share of positive items is $99/100$, and kappa is $0$.
* The same table is a probability table that is the product of its margins, with chance agreement
  below $1$, so its kappa is $0$ by the criterion for independent raters.
-/

@[expose] public section

open WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
open Domains.Biology.StatisticalGenetics.KappaAndPrevalence

namespace DomainsTest.Biology.StatisticalGenetics.KappaAndPrevalence

/-- Two judges of accuracy $9/10$ at the share $1/100$ of positive items agree on $41/50$ of the
items, with kappa $44/669$. -/
example : observed (judgeTable (1 / 100) (9 / 10) (9 / 10) (9 / 10) (9 / 10)) = 41 / 50 ∧
    kappa (judgeTable (1 / 100) (9 / 10) (9 / 10) (9 / 10) (9 / 10)) = 44 / 669 := by
  obtain ⟨h1, -, h3⟩ := equal_accuracy (1 / 100) (9 / 10)
  rw [h1, h3]
  norm_num

/-- Two judges of accuracy $7/10$ at the share $1/2$ of positive items agree on $29/50$ of the
items, with kappa $4/25$. -/
example : observed (judgeTable (1 / 2) (7 / 10) (7 / 10) (7 / 10) (7 / 10)) = 29 / 50 ∧
    kappa (judgeTable (1 / 2) (7 / 10) (7 / 10) (7 / 10) (7 / 10)) = 4 / 25 := by
  obtain ⟨h1, -, h3⟩ := equal_accuracy (1 / 2) (7 / 10)
  rw [h1, h3]
  norm_num

/-- At the share $1/2$ of positive items, kappa is $(2a - 1)^2$ for every real $a$. -/
example (a : ℝ) : kappa (judgeTable (1 / 2) a a a a) = (2 * a - 1) ^ 2 := by
  rw [(equal_accuracy (1 / 2) a).2.2,
    show (1 / 2 : ℝ) * (1 - 1 / 2) * (2 * a - 1) ^ 2 + a * (1 - a) = 1 / 4 by ring]
  ring

/-- For two judges that are always right and a share $0 < \pi < 1$ of positive items, the table is a
probability table with chance agreement below $1$ and perfect agreement, so its kappa is $1$. -/
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : kappa (judgeTable p 1 1 1 1) = 1 := by
  have hT : IsTable (judgeTable p 1 1 1 1) :=
    isTable_judgeTable hp0.le hp1.le zero_le_one le_rfl zero_le_one le_rfl zero_le_one le_rfl
      zero_le_one le_rfl
  obtain ⟨-, -, -, h4, -⟩ := agreement_beyond_chance p 1 1 1 1
  have hch : chance (judgeTable p 1 1 1 1) < 1 := by nlinarith
  refine (kappa_eq_one_iff _ hT hch).2 ?_
  rw [(equal_accuracy p 1).1]
  norm_num

/-- For two judges that are always right and no positive item, the chance agreement is $1$ and kappa
is $0/0 = 0$. -/
example : kappa (judgeTable 0 1 1 1 1) = 0 := by
  rw [(equal_accuracy 0 1).2.2]
  norm_num

/-- For two judges of accuracy $1/2$, kappa is $0$ for every real $\pi$. -/
example (p : ℝ) : kappa (judgeTable p (1 / 2) (1 / 2) (1 / 2) (1 / 2)) = 0 := by
  rw [(equal_accuracy p (1 / 2)).2.2]
  norm_num

/-- A judge that is always right and a judge that always marks positive agree on $99/100$ of the
items when the share of positive items is $99/100$, and kappa is $0$. -/
example : observed (judgeTable (99 / 100) 1 1 1 0) = 99 / 100 ∧
    kappa (judgeTable (99 / 100) 1 1 1 0) = 0 := by
  obtain ⟨-, h2, h3⟩ := constant_judge (99 / 100) 1 1 1 0 (by norm_num)
  exact ⟨h3, h2⟩

/-- The table of a judge that is always right and a judge that always marks positive, at the share
$99/100$, is a probability table that is the product of its margins with chance agreement below $1$,
so its kappa is $0$. -/
example : kappa (judgeTable (99 / 100) 1 1 1 0) = 0 := by
  have hT : IsTable (judgeTable (99 / 100) 1 1 1 0) :=
    isTable_judgeTable (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one le_rfl
      zero_le_one le_rfl le_rfl zero_le_one
  obtain ⟨h1, h2, -, h4, -⟩ := agreement_beyond_chance (99 / 100) 1 1 1 0
  refine kappa_eq_zero_of_independent _ hT (fun i j => ?_) (by norm_num at h4; linarith)
  fin_cases i <;> fin_cases j <;>
    simp [judgeTable, rowMargin, colMargin, Fin.sum_univ_two]

end DomainsTest.Biology.StatisticalGenetics.KappaAndPrevalence
