/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.StrokeVolume

/-!
# Cardiac output

Cardiac output for one ventricle with constant stroke volume per beat.
-/

@[expose] public section

namespace WantedExt.Biology.CardiacOutput

open StrokeVolumeWanted

/-- At heart rate `h ≥ 0` beats/min, a ventricle ejecting the same stroke volume `s ≥ 0` mL
on each beat has cardiac output `h * s` mL/min. Here `s` is the stroke volume for end-diastolic
and end-systolic volumes `V_d` and `V_s` in mL with `0 ≤ V_s ≤ V_d`. The output is nonnegative.

Source: J. G. Betts et al., *Anatomy and Physiology 2e* (OpenStax, 2022),
§19.4, “Resting Cardiac Output”, first three paragraphs and worked resting-output example
(one ventricle, heart rate times stroke volume). -/
def cardiacOutput (h V_d V_s : ℝ) (hh : 0 ≤ h) (hV_s : 0 ≤ V_s) (hV_sV_d : V_s ≤ V_d) :
    { CO : ℝ // CO = h * (strokeVolume V_d V_s hV_s hV_sV_d).1 ∧ 0 ≤ CO } :=
  ⟨h * (strokeVolume V_d V_s hV_s hV_sV_d).1, rfl, mul_nonneg hh (sub_nonneg.mpr hV_sV_d)⟩

end WantedExt.Biology.CardiacOutput
