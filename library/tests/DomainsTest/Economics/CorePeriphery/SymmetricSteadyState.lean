/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.CorePeriphery.SymmetricSteadyState
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the symmetric steady state of the core–periphery model

For expenditure share `0 < μ < 1`, elasticity `σ > 1`, iceberg cost `T > 1` and migration speed
`γ > 0`:

* the symmetric instantaneous equilibrium at the even split has incomes `1/2` in both regions, by
  the income equations;
* all skilled workers in region `1` can have equal real wages exactly when all of them in region
  `2` can;
* the share `1/3` has an instantaneous equilibrium with equal real wages exactly when `2/3` does.
-/

open WantedExt.Economics.KrugmanCorePeripheryWanted Domains.Economics.KrugmanCorePeriphery

namespace DomainsTest.Economics.CorePeriphery.SymmetricSteadyState

variable (μ σ T γ : ℝ) (hμ : μ ∈ Set.Ioo 0 1) (hσ : 1 < σ) (hT : 1 < T) (hγ : 0 < γ)

-- The symmetric instantaneous equilibrium at the even split has incomes `1/2`.
example : ∃ e : InstantaneousData,
    (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.IsInstantaneous (1 / 2) e ∧
      e.income₁ = 1 / 2 ∧ e.income₂ = 1 / 2 := by
  obtain ⟨⟨e, he, -, -, h₁, h₂, -⟩, -, -⟩ := symmetric_steady_state μ σ T γ hμ hσ hT hγ
  obtain ⟨-, -, -, -, -, -, hinst, -⟩ := (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).2
  obtain ⟨-, -, -, -, -, hY₁, hY₂, -⟩ := (hinst _ e).1 he
  refine ⟨e, he, ?_, ?_⟩
  · rw [hY₁, h₁]
    ring
  · rw [hY₂, h₂]
    ring

-- All skilled workers in region `1` can have equal real wages exactly when all in region `2` can.
example : (0 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares ↔
    (1 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
  simpa using (symmetric_steady_state μ σ T γ hμ hσ hT hγ).2.2 0 ⟨le_rfl, zero_le_one⟩

-- The share `1/3` has equal real wages in some instantaneous equilibrium exactly when `2/3` does.
example : (1 / 3 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares ↔
    (2 / 3 : ℝ) ∈ (krugmanCorePeripheryModel μ σ T γ hμ hσ hT hγ).1.equalWageShares := by
  have h := (symmetric_steady_state μ σ T γ hμ hσ hT hγ).2.2 (1 / 3) ⟨by norm_num, by norm_num⟩
  rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h

end DomainsTest.Economics.CorePeriphery.SymmetricSteadyState
