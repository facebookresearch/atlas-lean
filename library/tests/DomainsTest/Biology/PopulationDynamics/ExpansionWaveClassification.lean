/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.StemCellSlowManifold
import Domains.Biology.PopulationDynamics.ExpansionWaveClassification
import Mathlib.Tactic.NormNum

/-! # Boundary tests for the velocity-ratio classification -/

open Biology.ExpansionWave

example : classify 1 1 (cooperativeSpeed 1 1 2) = some .pulled := by
  rw [classify_cooperativeSpeed (by norm_num) (by norm_num)]; norm_num

example : classify 1 1 (cooperativeSpeed 1 1 3) = some .semipushed := by
  rw [classify_cooperativeSpeed (by norm_num) (by norm_num)]; norm_num

example : classify 1 1 (cooperativeSpeed 1 1 4) = some .fullyPushed := by
  rw [classify_cooperativeSpeed (by norm_num) (by norm_num)]; norm_num

example : classify 1 (-1) 1 = some .fullyPushed := by norm_num [classify]

example : classify 1 0 1 = none := by norm_num [classify]

example : classify 1 1 1 = none := by norm_num [classify, fisherSpeed]

-- A positive linear decay exponent supplies the Fisher bound for the ratio classifier.
open Domains.Biology.CancerGenomics.StemCellSlowManifold in
example {D r v k : ℝ} (hD : 0 < D) (hr : 0 < r) (hk : 0 < k)
    (hchar : D * k ^ 2 - v * k + r = 0) :
    classify D r v = some .pulled ↔ v = fisherSpeed D r :=
  (classify_iff hD hr ((isLeast_linearSpreadingSpeed hD hr).2 ⟨k, hk, hchar⟩)).1

-- For D = 1, g = 2 and θ = 0 the cubic speed is 1. There is no positive Fisher speed,
-- but the profile still distinguishes this fully pushed front without a Fisher ratio.
example : Real.sqrt (2 * 1 / 2) * (1 - 2 * (0 : ℝ)) = 1 ∧
    classify 1 0 1 = none ∧ classifyCubic 1 2 0 = some .fullyPushed := by
  norm_num [classify, classifyCubic]

example : classifyCubic 1 2 (-(1 / 2)) = some .pulled ∧
    classifyCubic 1 2 (-(3 / 8)) = some .semipushed ∧
    classifyCubic 1 2 (-(1 / 4)) = some .fullyPushed ∧ classifyCubic 1 2 (1 / 2) = none := by
  norm_num [classifyCubic]

-- The trigonometric quotients cannot simply be read with Lean's division by zero.
-- At zero Allee threshold the two defining beta-integral ratios are both positive.
example : cubicFluctuations 1 2 1 1 1 0 = (9 / 8, 1 / 2) := by
  have b (z : ℝ) (hz : 0 < z) : (Complex.betaIntegral 1 (z : ℂ)).re = 1 / z := by
    rw [Complex.betaIntegral_symm, Complex.betaIntegral_eval_one_right hz,
      ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have h₁ := b 1 (by norm_num)
  have h₂ := b 2 (by norm_num)
  have h₃ := b 3 (by norm_num)
  have h₄ := b 4 (by norm_num)
  norm_num at h₁ h₂ h₃ h₄
  norm_num [cubicFluctuations, h₁, h₂, h₃, h₄]
