/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ConvexIncidenceSEIQR
import Mathlib.Tactic.NormNum

/-! # Checks of the equation and compartment order of the convex-incidence SEIQR model -/

open Domains.Biology.Epidemiology.ConvexIncidenceSEIQR

private def rates : Rates where
  b := 12
  β := 2
  δ := 1
  μ := 1
  η := 5
  progression := 3
  γ := 7
  ε := 1
  d₁ := 2
  d₂ := 4
  d₃ := 6
  τ := 8

-- With S = 3 and I = 2, the incidence term is 36, not the minus-sign value −12.
example : rates.field ![3, 1, 2, 4, 5] 1 = 28 := by
  norm_num [Rates.field, Rates.exposedExit, rates]

-- The infected-to-quarantine and quarantine-to-recovered terms are distinct transfers.
example : rates.field ![3, 1, 2, 4, 5] 3 = -10 := by
  norm_num [Rates.field, rates, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

example : rates.field ![3, 1, 2, 4, 5] 4 = 56 := by
  norm_num [Rates.field, rates, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

example : rates.newInfectionMatrix = !![0, 2; 0, 0] := by
  have h : (12 : ℝ) / (5 + 1 + 6) = 1 := by norm_num
  simp [Rates.newInfectionMatrix, Rates.diseaseFree, Rates.susceptibleExit, rates, h]

example : rates.transferMatrix = !![8, 0; -3, 11] := by
  norm_num [Rates.transferMatrix, Rates.exposedExit, Rates.infectiousExit, rates]
