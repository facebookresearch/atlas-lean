/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.HumanSuperficialNephron

/-!
# Tests for the calibrated human superficial nephron

* The calibration constraints are met by calibration data for a cortex with one location and for a
  cortex with two locations.
* In every calibrated model, the interstitial Na⁺ concentration at depth 11 mm, midway through the
  inner medulla, is 269 mM, and the urea concentration at depth 2.5 mm, midway through the outer
  medulla, is 32.5 mM.
* In every calibrated model, the connecting-tubule fraction is 1 and the inner-medullary collecting
  ducts per nephron are 0.1 at the entrance of their segments.
* `Solute` has fifteen elements.
-/

namespace DomainsTest.Biology.Physiology.HumanSuperficialNephron

open WantedExt.Biology.HumanSuperficialNephronWanted

/-- The calibration constraints are satisfiable for a cortex with a single location. -/
example : ∃ d : CalibrationData Unit, IsCalibrated Unit () d :=
  ⟨_, (calibratedHumanSuperficialNephron Unit ()).2⟩

/-- The calibration constraints are satisfiable for a cortex with two locations, marking either. -/
example (c₀ : Bool) : ∃ d : CalibrationData Bool, IsCalibrated Bool c₀ d :=
  ⟨_, (calibratedHumanSuperficialNephron Bool c₀).2⟩

/-- Midway through the inner medulla, at depth 11 mm, the interstitial Na⁺ concentration of every
calibrated model is 269 mM, halfway between the boundary value 299 mM and the tip value 239 mM. -/
example (Cortex : Type) (c₀ : Cortex) (d : CalibrationData Cortex)
    (h : IsCalibrated Cortex c₀ d) : (d.medullary 11).observe .sodium = 269 := by
  rw [h.inner_interpolation .sodium 11 (by norm_num) (by norm_num),
    AffineMap.lineMap_apply_ring']
  norm_num [boundaryValues]

/-- Midway through the outer medulla, at depth 2.5 mm, the interstitial urea concentration of every
calibrated model is 32.5 mM, halfway between the cortex value 5 mM and the boundary value 60 mM. -/
example (Cortex : Type) (c₀ : Cortex) (d : CalibrationData Cortex)
    (h : IsCalibrated Cortex c₀ d) : (d.medullary 2.5).observe .urea = 32.5 := by
  rw [h.outer_interpolation .urea 2.5 (by norm_num) (by norm_num), AffineMap.lineMap_apply_ring']
  norm_num [boundaryValues]

/-- The construction has 269 mM interstitial Na⁺ at depth 11 mm. -/
example : ((calibratedHumanSuperficialNephron Unit ()).1.medullary 11).observe .sodium = 269 := by
  rw [(calibratedHumanSuperficialNephron Unit ()).2.inner_interpolation .sodium 11 (by norm_num)
    (by norm_num), AffineMap.lineMap_apply_ring']
  norm_num [boundaryValues]

/-- At the entrance of the connecting tubule, the fraction of tubules remaining is 1. -/
example (Cortex : Type) (c₀ : Cortex) (d : CalibrationData Cortex)
    (h : IsCalibrated Cortex c₀ d) : d.cntFraction 0 = 1 := by
  rw [h.cnt_coalescence 0 le_rfl h.cnt_length_pos.le]
  simp

/-- At the entrance of the inner-medullary collecting duct, there are 0.1 ducts per nephron. -/
example (Cortex : Type) (c₀ : Cortex) (d : CalibrationData Cortex)
    (h : IsCalibrated Cortex c₀ d) : d.imcdDuctsPerNephron 0 = 0.1 := by
  rw [h.imcd_coalescence 0 le_rfl h.imcd_length_pos.le]
  simp

/-- `Solute` has fifteen elements. -/
example : Nat.card Solute = 15 := by
  obtain ⟨e⟩ := (calibratedHumanSuperficialNephron Unit ()).2.solute_count
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end DomainsTest.Biology.Physiology.HumanSuperficialNephron
