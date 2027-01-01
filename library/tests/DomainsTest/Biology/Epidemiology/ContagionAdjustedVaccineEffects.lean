/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects.Identification
import Mathlib.Tactic.NormNum

/-! # Checks of the within-partnership time decomposition and mixture identity -/

open Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects
open MeasureTheory Set
open scoped ENNReal

private def fixture : Partnership Bool Unit where
  treatment := fun _ => (false, true)
  covariates := fun _ => ((), ())
  outsideTime := fun i _ ω => if i then 4 else if ω then 1 else 2
  residualTime := fun _ _ _ _ => 0
  actualOutside := fun i _ => if i then 4 else 2
  actualResidual := fun _ _ => 10

-- At the exposure time itself, a zero residual does not count as a *prior* infection.
example : ¬ fixture.controlledTime false 2 (false, true) false < 2 := by
  rw [Partnership.controlledTime_lt_iff_before _ _ _ le_rfl]
  exact lt_irrefl _

-- Before exposure a strictly earlier outside infection still counts.
example : fixture.controlledTime false 2 (false, true) true < 2 := by
  rw [Partnership.controlledTime_lt_iff_before _ _ _ le_rfl]
  norm_num [fixture]

-- Delaying the second infection by any residual does not shift the first event.
example : min (fixture.observedTime false false) (fixture.observedTime true false) = 2 := by
  have h : fixture.actualOutside false false ≠ fixture.actualOutside (!false) false := by
    norm_num [fixture]
  calc
    _ = min (fixture.actualOutside false false) (fixture.actualOutside (!false) false) :=
      Partnership.min_observedTime_eq_min_actualOutside _ _ _ h
    _ = 2 := by norm_num [fixture]

-- Assignment enrichment with lower partner-arm risk creates a negative observed contrast.
example : ((1 / 4 : ℝ) * (3 / 4) + (3 / 4) * (1 - 3 / 4)) -
    ((1 / 4 : ℝ) * (1 / 4) + (3 / 4) * (1 - 1 / 4)) = -1 / 4 := by
  rw [attackRate_mixture_difference]
  norm_num

private def mediatorFixture : Partnership Unit Unit where
  treatment := fun _ => (false, true)
  covariates := fun _ => ((), ())
  outsideTime := fun i x _ => if i then (if x.2 then 1 else 4) else ⊤
  residualTime := fun _ _ x _ => if x.2 then 1 else 4
  actualOutside := fun i _ => if i then 1 else ⊤
  actualResidual := fun _ _ => 1

-- Keeping treatment (0,1) fixed, switching the time mediator from untreated to treated
-- moves the first person's infection from after the horizon 3 to before it.
example : mediatorFixture.naturalTime false false (false, true) () = 5 ∧
    mediatorFixture.naturalTime false true (false, true) () = 2 := by
  norm_num [mediatorFixture, Partnership.naturalTime, Partnership.controlledTime, setArm]

-- Both natural infectiousness terms use time 4. Replacing it by time 1 would give effect 1.
example : mediatorFixture.naturalInfectiousnessEffect (Measure.dirac ()) false 3 (false, false) =
    0 := by
  have h₁ : mediatorFixture.naturalTime false false (false, true) ⁻¹' Iio 3 = (∅ : Set Unit) := by
    ext ω
    norm_num [mediatorFixture, Partnership.naturalTime, Partnership.controlledTime, setArm]
  have h₀ : mediatorFixture.naturalTime false false (false, false) ⁻¹' Iio 3 = (∅ : Set Unit) := by
    ext ω
    norm_num [mediatorFixture, Partnership.naturalTime, Partnership.controlledTime, setArm]
  unfold Partnership.naturalInfectiousnessEffect Partnership.risk
  change (Measure.dirac ()).real (mediatorFixture.naturalTime false false (false, true) ⁻¹' Iio 3) -
    (Measure.dirac ()).real (mediatorFixture.naturalTime false false (false, false) ⁻¹' Iio 3) = 0
  simp only [h₁, h₀, measureReal_empty, sub_self]

-- At horizon 3 the treated partner has status true and the untreated partner has status false.
-- Giving both binary terms the untreated status would change this contrast from 1 to 0.
example : mediatorFixture.binaryInfectiousnessEfficacy (Measure.dirac ())
    (fun y x _ => y && x.2) 3 = 1 := by
  have hp (ω : Unit) : mediatorFixture.naturalTime true false (false, true) ω < 3 := by
    norm_num [mediatorFixture, Partnership.naturalTime, Partnership.controlledTime, setArm]
  simp [Partnership.binaryInfectiousnessEfficacy, hp]
