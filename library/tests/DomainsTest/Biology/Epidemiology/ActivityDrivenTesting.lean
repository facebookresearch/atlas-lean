/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActivityDrivenTesting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for testing and quarantine on an activity-driven network
-/

namespace DomainsTest.Biology.Epidemiology.ActivityDrivenTesting

open Domains.Biology.Epidemiology.ActivityDrivenTesting
open Parameters

-- Half coverage with full efficacy against both transmission and severity.
private noncomputable def model : Parameters :=
  { lam := 1, η := 0, σ := 0, v := 1 / 2, γt := 1, pq := 1 / 2, γq := 1, β := 1 / 4 }

example : model.transmission = 1 ∧ model.mild = 3 / 4 ∧ model.testingThreshold = 1 / 2 := by
  norm_num [testingThreshold, transmission, mild, model]

-- Complete distancing suppresses transmission. The threshold can be negative.
example : { model with σ := 1 }.testingThreshold = -(1 / 4) := by
  norm_num [testingThreshold, transmission, model]

-- In a pair, the susceptible necessarily meets the infectious partner, not a draw from the
-- whole population. Severe infections go directly to quarantine.
example : model.finiteField (1 / 8) ![![1, 0, 0], ![0, 1, 0]] 0 = ![-1, 3 / 4, 1 / 4] := by
  have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  funext k
  fin_cases k <;> norm_num [finiteField, h, drift, transmission, mild, model]

-- Below the threshold both testing and severe infections supply the quarantine compartment.
example : model.endemic (1 / 8) = ![1 / 2, 1 / 4, 1 / 4] := by
  funext k
  fin_cases k <;> norm_num [endemic, transmission, mild, model]

example : model.limitingField (1 / 8) ![1 / 2, 1 / 4, 1 / 4] = 0 := by
  funext k
  fin_cases k <;> norm_num [limitingField, drift, transmission, mild, model]

-- At equality, the algebraic branch meets the disease-free state.
example : model.endemic model.testingThreshold = ![1, 0, 0] := by
  funext k
  fin_cases k <;> norm_num [endemic, testingThreshold, transmission, mild, model]

end DomainsTest.Biology.Epidemiology.ActivityDrivenTesting
