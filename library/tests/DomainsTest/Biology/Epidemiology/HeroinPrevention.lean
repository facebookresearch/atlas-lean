/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeroinPrevention

/-!
# Checks for the heroin model with information-driven prevention
-/

namespace DomainsTest.Biology.Epidemiology.HeroinPrevention

open Domains.Biology.Epidemiology.HeroinPrevention

private def rates : Params where
  Λ := 3
  μ := 1
  β₁ := 1
  β₂ := 2
  p := 3
  δ₁ := 0
  δ₂ := 0
  θ := 1
  u₁ := 1
  ρ := 2
  a := 4
  b := 1
  a₀ := 2

-- The information coordinate does not count towards the population ceiling.
example : ![1, 1, 1, 0, 6] ∈ region rates := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [rates]
  · norm_num [rates]

example : ![1, 1, 1, 0, 7] ∉ region rates := by
  intro h
  have hz := h.2.2
  norm_num [rates] at hz

-- All three contact terms are nonzero here, as is the saturation correction.
example : field rates ![1, 1, 1, 0, 2] = ![-3, -1, 0, 4, -2] := by
  funext i
  fin_cases i <;> norm_num [field, initiation, removal, rates]

-- The local threshold holds, but the ratio used in the global condition is three.
example : reproductionNumber rates = 3 / 4 ∧
    reproductionNumber { rates with p := 0 } = 3 := by
  constructor <;> rw [reproductionNumber_eq _ (by norm_num [rates])] <;> norm_num [rates]

-- Without prevention or treatment entry there is a nontrivial equilibrium on the boundary.
example : field { rates with p := 0, u₁ := 0 } ![1, 2, 0, 0, 4 / 3] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, initiation, removal, rates]

end DomainsTest.Biology.Epidemiology.HeroinPrevention
