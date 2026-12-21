/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.CorePeriphery.ConstantMobileExpenditure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for constant mobile expenditure in the core–periphery model

For expenditure share `0 < μ < 1`, elasticity `σ > 1`, iceberg cost `T > 1` and migration speed
`γ > 0`:

* when all skilled workers live in region `1`, every instantaneous equilibrium pays them the wage
  `1`, and likewise in region `2`;
* at the even split, the two wages of every instantaneous equilibrium add up to `2`.

The condition `μ < 1` is needed: for the general data `modelData` with `μ = 1`, `σ = 2`, `T = 4`,
the incomes `2` and `0`, the price indices `2` and `8` and the wages `2` and `1` form an
instantaneous equilibrium at the share `1`, where the skilled workers' expenditure is `2`.
-/

open WantedExt.Economics.KrugmanCorePeripheryWanted Domains.Economics.KrugmanCorePeriphery

namespace DomainsTest.Economics.CorePeriphery.ConstantMobileExpenditure

variable (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T) (hγ : 0 < γ)

-- With all skilled workers in region `1`, their wage is `1`.
example (e : InstantaneousData)
    (he : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous 1 e) :
    e.wage₁ = 1 := by
  have h := mobile_expenditure_eq_one μ σ T γ hμ hσ hT hγ he
  linarith

-- With all skilled workers in region `2`, their wage is `1`.
example (e : InstantaneousData)
    (he : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous 0 e) :
    e.wage₂ = 1 := by
  have h := mobile_expenditure_eq_one μ σ T γ hμ hσ hT hγ he
  linarith

-- At the even split, the two wages add up to `2`.
example (e : InstantaneousData)
    (he : (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous (1 / 2) e) :
    e.wage₁ + e.wage₂ = 2 := by
  have h := mobile_expenditure_eq_one μ σ T γ hμ hσ hT hγ he
  linarith

-- For `μ = 1` the expenditure need not be `1`: an instantaneous equilibrium of the general data
-- at the share `1` with expenditure `2`.
example (γ : ℝ) :
    (modelData 1 2 4 γ).IsInstantaneous 1 ⟨2, 0, 2, 8, 2, 1⟩ ∧
      (1 : ℝ) * 2 + (1 - 1) * 1 ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  dsimp only [modelData]
  norm_num [Real.rpow_neg_one, Real.rpow_two]

end DomainsTest.Economics.CorePeriphery.ConstantMobileExpenditure
