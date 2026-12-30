/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EqualGrowthStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Stability correspondence when all payoffs tie -/

open Matrix
open MathlibExt.Biology.Demography.LifeTable
open Domains.Biology.Ecology.DensityGame
open Domains.Biology.Ecology.EqualGrowthDensityGame

namespace DomainsTest.Biology.Ecology.EqualGrowthStability

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 2, 2]

example : (Stable (DensityPath 1 A) ![1, 1] ↔ Stable (FrequencyPath A) ![1/2, 1/2]) ∧
    (Attracting (DensityPath 1 A) ![1, 1] ↔ Attracting (FrequencyPath A) ![1/2, 1/2]) := by
  have hA : ∀ i j, 0 < A i j := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hv : IsValidPopulation (![1, 1] : Fin 2 → ℝ) := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have he : field (fun _ => 1) A ![1, 1] = 0 := by
    funext i
    fin_cases i <;> norm_num [field_apply, mulVec, dotProduct, A, Fin.sum_univ_two]
  have hs : populationShare (![1, 1] : Fin 2 → ℝ) = ![1/2, 1/2] := by
    funext i
    fin_cases i <;> norm_num [populationShare, Fin.sum_univ_two]
  simpa only [hs] using (equilibrium_correspondence zero_lt_one hA).2 _ hv he

end DomainsTest.Biology.Ecology.EqualGrowthStability
