/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.StrokeVolume
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.StrokeVolumeWanted

#check @strokeVolume

-- The docstring's example: end-diastolic volume 130 mL and end-systolic volume 60 mL give 70 mL.
example : (strokeVolume 130 60 (by norm_num) (by norm_num)).1 = 70 := by
  rw [(strokeVolume 130 60 (by norm_num) (by norm_num)).2]
  norm_num

-- Equal volumes give zero stroke volume.
example (V : ℝ) (hV : 0 ≤ V) : (strokeVolume V V hV le_rfl).1 = 0 := by
  rw [(strokeVolume V V hV le_rfl).2, sub_self]
