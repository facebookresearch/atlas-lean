/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SlowNoise
import Mathlib.Tactic.NormNum

/-! # SIS variance scaling at a fixed rate and under a slow ramp -/

open Domains.Biology.Epidemiology.SlowNoise Filter Topology
open scoped NNReal

-- The derivative at zero vanishes at the crossing. Above it the endemic derivative is negative.
example : HasDerivAt (drift 2 2) 0 0 := by
  simpa using ((powerLaw 2 1 (by norm_num) (by norm_num)).1 2 (by norm_num)).2.2.1

example : HasDerivAt (drift 3 2) (-1) (1 / 3) := by
  convert ((powerLaw 2 1 (by norm_num) (by norm_num)).1 3 (by norm_num)).2.2.2 using 1 <;>
    norm_num

example : Tendsto (fun r : ℝ => frozen (2 * r) 2 1) (𝓝[<] 1) atTop :=
  (powerLaw 2 1 (by norm_num) (by norm_num)).2.2.1

example : frozen 1 2 1 = 1 ^ 2 / (2 * 2 * (1 - 1 / 2)) :=
  ((powerLaw 2 1 (by norm_num) (by norm_num)).2.1 1 (by norm_num) (by norm_num)).1

-- The initial moving variance is zero even when the frozen variance is positive.
example : moving 1 2 1 (1 / 8) 0 = 0 ∧ frozen 1 2 1 = 1 / 2 := by
  norm_num [moving, frozen]

example : 0 ≤ 1 - moving 1 2 1 (1 / 8) 4 / frozen (1 + (1 / 8) * 4) 2 1 := by
  exact ((powerLaw 2 1 (by norm_num) (by norm_num)).2.2.2 1 (1 / 8) 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
