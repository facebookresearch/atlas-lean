/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.EarthScience.OverturningHysteresis
import Mathlib.Tactic.NormNum

/-!
# Tests for the width of an Atlantic overturning hysteresis loop

The width of a loop with thresholds `0.1` Sv and `0.34` Sv is `0.24` Sv, and the width is
positive when the restart threshold is below the shutdown threshold.
-/

namespace Domains.EarthScience.OverturningHysteresisTest

open Domains.EarthScience.OverturningHysteresis

/-- Thresholds `0.1` Sv and `0.34` Sv give the width `0.24` Sv. -/
example : hysteresisWidth 0.1 0.34 = 0.24 := by
  norm_num [hysteresisWidth]

/-- The hysteresis width is positive when `Fon < Foff`. -/
example (Fon Foff : ℝ) (h : Fon < Foff) : 0 < hysteresisWidth Fon Foff :=
  sub_pos.mpr h

end Domains.EarthScience.OverturningHysteresisTest
