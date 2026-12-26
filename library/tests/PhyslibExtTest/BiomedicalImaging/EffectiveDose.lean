/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.BiomedicalImaging.EffectiveDose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Count

/-! # Tests for effective dose -/

open MeasureTheory WantedExt.Physics

-- Average the two reference doses within each tissue before weighting the tissues.
example :
    let energyM : Unit → SignedMeasure Bool := fun _ => VectorMeasure.dirac false 2
    let energyF : Unit → SignedMeasure Bool := fun _ => VectorMeasure.dirac true 6
    let dose := fun (energy : Unit → SignedMeasure Bool) (t : Bool) =>
      (equivalentDose Measure.count {t} (measurableSet_singleton t) (by simp)
        {()} (fun _ => 2) energy).val
    (effectiveDose Measure.count Measure.count
      (fun t : Bool => {t}) (fun t => {t}) measurableSet_singleton measurableSet_singleton
      (fun t => by simp) (fun t => by simp)
      {()} (fun _ => 2) energyM energyF (fun t => if t then 3 / 4 else 1 / 4)).val =
        1 / 4 * ((dose energyM false + dose energyF false) / 2) +
        3 / 4 * ((dose energyM true + dose energyF true) / 2) := by
  dsimp only [effectiveDose]
  rw [Fintype.sum_bool]
  exact add_comm _ _

-- With no radiation contributions, neither model contributes to the sum.
example {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (effectiveDose (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (fun _ : ι => {false}) (fun _ => {true}) (fun _ => measurableSet_singleton _)
      (fun _ => measurableSet_singleton _) (fun _ => by simp)
      (fun _ => by simp) (∅ : Finset Unit) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) w).val = 0 := by
  simp [effectiveDose, equivalentDose]
