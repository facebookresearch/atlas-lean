/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EqualGrowthDensityGame
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Frequency clocks and the effect of unequal rates -/

open Matrix Filter Set
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Demography.LifeTable
open Domains.Biology.Ecology.DensityGame
open Domains.Biology.Ecology.EqualGrowthDensityGame

namespace DomainsTest.Biology.Ecology.EqualGrowthDensityGame

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, 2]

-- The clock runs to infinity even at a pure initial population.
example : ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 0] ∧ IsForwardSolution (field (fun _ => 1) A) x ∧
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop := by
  have hA : ∀ i j, 0 < A i j := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have h0 : IsValidPopulation (![1, 0] : Fin 2 → ℝ) := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  obtain ⟨x, hx, hs⟩ := exists_density zero_lt_one hA h0
  obtain ⟨τ, ht, hm, hlim, _⟩ := frequency_clock zero_lt_one hA hs (by rwa [hx])
  exact ⟨x, hx, hs, τ, ht, hm, hlim⟩

-- With unequal rates, at the same frequency 1/2 the drift changes sign along a ray.
example {x y : ℝ → Fin 2 → ℝ} (hx : x 0 = ![1/4, 1/4]) (hy : y 0 = ![1/2, 1/2])
    (dx : HasDerivAt x (field ![2, 1] A (x 0)) 0) (dy : HasDerivAt y (field ![2, 1] A (y 0)) 0) :
    populationShare (x 0) 0 = populationShare (y 0) 0 ∧
    0 < deriv (fun t => populationShare (x t) 0) 0 ∧
    deriv (fun t => populationShare (y t) 0) 0 < 0 := by
  rw [(instantaneous_rates dx (by norm_num [hx, Fin.sum_univ_two])).2.deriv,
    (instantaneous_rates dy (by norm_num [hy, Fin.sum_univ_two])).2.deriv]
  norm_num [hx, hy, carryingCapacity, populationShare, A, mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.Ecology.EqualGrowthDensityGame
