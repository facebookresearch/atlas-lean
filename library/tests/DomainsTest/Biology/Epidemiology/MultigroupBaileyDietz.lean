/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.MultigroupBaileyDietz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests at the threshold and on the face with no recovered hosts. -/

open Matrix Domains.Biology.Epidemiology.MultigroupBaileyDietz

namespace DomainsTest.Biology.Epidemiology.MultigroupBaileyDietz

private noncomputable def rates : Demography (Fin 1) where
  Λh := 1
  Λv := 1
  μh := 1
  μv := 1
  γ := 0
  Λh_pos _ := one_pos
  Λv_pos _ := one_pos
  μh_pos _ := one_pos
  μv_pos _ := one_pos
  γ_nonneg _ := le_rfl

-- Unit contacts and no recovery give the equality case of the threshold.
example : basicReproductionNumber rates 1 1 ^ 2 = 1 := by
  rw [(basicReproductionNumber_formulas rates 1 1).2]
  simp [rates, spectrum.spectralRadius_one]

-- With both contacts doubled the positive equilibrium lies on the host-total boundary.
example :
    let x : Fin 3 → Fin 1 → ℝ := fun _ _ => 1 / 2
    x ∈ feasibleStates rates ∧ reducedField rates (2 • 1) (2 • 1) x = 0 := by
  intro x
  refine ⟨⟨fun k i => ?_, fun i => ?_, fun i => ?_⟩, ?_⟩
  · norm_num [x]
  · norm_num [x, rates]
  · norm_num [x, rates]
  · funext k i
    fin_cases k <;> norm_num [x, rates, reducedField, Matrix.smul_mulVec]

-- Infection-free states have zero infection derivatives even away from equilibrium.
example {ι : Type*} [Fintype ι] (p : Demography ι) (L M : Matrix ι ι ℝ) (s : ι → ℝ) :
    reducedField p L M ![s, 0, 0] = ![p.Λh - p.μh * s, 0, 0] := by
  simp [reducedField]

end DomainsTest.Biology.Epidemiology.MultigroupBaileyDietz
