/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.SessionSpirometryRatio

open WantedExt.Biology.SessionSpirometryRatio
open sessionSpirometryRatio

-- The largest FEV₁ and the largest FVC come from different maneuvers.
example : fromReadings (α := ℚ) [(2.80, true), (2.75, true)] [(3.60, true), (3.70, true)] =
    some (2.80 / 3.70) := by decide +kernel

-- Only one quantity needs to fall back to usable readings.
example : fromReadings (α := ℚ) [(2, true), (3, false)] [(3, false), (4, false)] =
    some (1 / 2) := by decide +kernel
example : fromReadings (α := ℚ) [(2, false)] [(4, true), (5, false)] =
    some (1 / 2) := by decide +kernel

example : fromReadings (α := ℚ) [] [(4, true)] = none := by decide +kernel
example : fromReadings (α := ℚ) [(3, true)] [] = none := by decide +kernel
example : fromReadings (α := ℚ) [(3, true)] [(0, true), (4, false)] = none := by decide +kernel
example : fromReadings (α := ℚ) [(3, true)] [(-1, false)] = none := by decide +kernel

-- A complete acceptable trace supplies both quantities, outranking a larger usable FEV₁.
example (t : ℝ) (ht : 1 < t) :
    sessionSpirometryRatio [(t, false)] [] [⟨0, ⟨t, by simpa using ht.le⟩, id⟩] =
      some (1 / t) := by
  simp [sessionSpirometryRatio, fromReadings, zero_lt_one.trans ht,
    WantedExt.Biology.ForcedExpiratoryVolumesWanted.forcedExpiratoryVolumes]
