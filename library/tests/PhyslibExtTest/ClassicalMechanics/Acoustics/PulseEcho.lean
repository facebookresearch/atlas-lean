/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum

import PhyslibExt.ClassicalMechanics.Acoustics.PulseEcho

/-!
# Pulse-echo depth checks

Focused checks for `PhyslibExt.ClassicalMechanics.Acoustics.PulseEcho`: at the speed `1540`, an
echo time of `80 × 10⁻⁶` gives the depth `0.0616`; a reflector at the depth `0.0616` gives that
echo time back; and at the speed `1450` the same echo time gives the depth `0.058`.

These are elaboration and non-vacuity checks, not new results.
-/

open Acoustics

/-- At the speed `1540`, the echo time `80 × 10⁻⁶` gives the depth `0.0616`. -/
example {d : ℝ} (h : (80 / 1000000 : ℝ) = d / 1540 + d / 1540) : d = 0.0616 := by
  rw [(pulse_echo_depth (by norm_num)).1 h]
  norm_num

/-- At the speed `1540`, the depth `0.0616` gives the echo time `80 × 10⁻⁶`. -/
example : (80 / 1000000 : ℝ) = 0.0616 / 1540 + 0.0616 / 1540 :=
  (pulse_echo_depth (by norm_num)).2 (by norm_num)

/-- At the speed `1450`, the echo time `80 × 10⁻⁶` gives the depth `0.058`. -/
example {d : ℝ} (h : (80 / 1000000 : ℝ) = d / 1450 + d / 1450) : d = 0.058 := by
  rw [(pulse_echo_depth (by norm_num)).1 h]
  norm_num
