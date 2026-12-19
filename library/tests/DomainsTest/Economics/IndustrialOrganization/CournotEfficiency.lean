/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.CournotEfficiency
import Mathlib.Tactic

open MathlibExt.Economics.Cournot.LinearEfficiency

private noncomputable def c : Fin 3 → ℝ := ![0, 1/6, 1/6]
private noncomputable def x : Fin 3 → ℝ := ![1/3, 1/6, 1/6]

-- Each firm optimizes against all nonnegative deviations, even beyond the choke quantity.
private theorem three_firms : IsEquilibrium 1 1 c x := by
  have tot : ∑ i, x i = 2 / 3 := by norm_num [x, Fin.sum_univ_succ]
  refine ⟨by intro i; fin_cases i <;> norm_num [x], ?_⟩
  intro i z hz; rw [tot]; fin_cases i <;> norm_num [c, x, max_def] <;>
    split_ifs <;> nlinarith [sq_nonneg (z - 1 / 3), sq_nonneg (z - 1 / 6)]

-- Efficiency is 7/9, measured against efficient production of one by the zero-cost firm.
example : welfare 1 1 c x / welfare 1 1 c ![1, 0, 0] = 7 / 9 := by
  norm_num [welfare, Fin.sum_univ_succ, c, x, min_def]

example (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    2 * welfare 1 1 c y ≤ 3 * welfare 1 1 c x :=
  two_thirds (by norm_num) (by norm_num) c x (by intro i; fin_cases i <;> norm_num [c])
    ⟨0, by norm_num [c]⟩ three_firms y hy

-- When both firms are costless, production beyond saturation can be Nash; the price stays
-- zero if either goes inactive. Surplus equals the maximum, rather than continuing to fall.
example : IsEquilibrium 1 1 (fun _ : Fin 2 => 0) ![1, 1] ∧
    welfare 1 1 (fun _ : Fin 2 => 0) ![1, 1] = 1 / 2 := by
  constructor
  · refine ⟨by intro i; fin_cases i <;> norm_num, ?_⟩
    intro i z hz; fin_cases i <;> norm_num [Fin.sum_univ_two, max_def] <;> split_ifs <;> linarith
  · norm_num [welfare, Fin.sum_univ_two]
