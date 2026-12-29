/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.LatencySuperinfection

/-! # Tests for the resident equilibrium and neutral mutant at zero latency -/

open Biology.Epidemiology.LatencySuperinfection
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix Filter

namespace DomainsTest.Biology.LatencySuperinfection

private noncomputable def params : Parameters where
  δ := 1
  μ := 1
  α₂ := 2
  ν₂ := 1
  b₁ := 3
  b₂ := 1
  αInf := 0
  c₁ := 1
  c₂ := 2
  νInf := 0
  σ := 1
  sigma_pos := zero_lt_one
  F := fun t => t + 1
  initial := zero_add _
  increasing := by intro t _; simp
  unbounded := tendsto_atTop_add_const_right _ 1 tendsto_id

private noncomputable def state : Fin 4 → ℝ := ![1 / 2, 2 / 7, 1 / 7, 1 / 14]

example : params.endemicState 0 = state := by
  norm_num [Parameters.endemicState, Parameters.basicRatio, Parameters.transmission,
    Parameters.progression, params, state]

example : params.residentField 0 state = 0 := by
  funext j
  fin_cases j <;> norm_num [Parameters.residentField, Parameters.transmission,
    Parameters.progression, params, state]

example : R0 (params.mutantInfections 0 state) (params.mutantTransfers 0 0 state) = 1 := by
  have hx : 0 ≤ state := by intro j; fin_cases j <;> norm_num [state]
  have h := params.mutant_reproduction_number (t := 0) (y := 0) le_rfl le_rfl hx
    (by norm_num [Parameters.progression, Parameters.transmission, params, state])
    (by norm_num [params])
  rw [h.1]
  norm_num [Parameters.progression, Parameters.transmission, params, state]

end DomainsTest.Biology.LatencySuperinfection
