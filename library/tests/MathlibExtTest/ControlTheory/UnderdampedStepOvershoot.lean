/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.UnderdampedStepOvershoot
import Mathlib.Tactic.NormNum

/-!
# Tests for the step response and overshoot of an underdamped second-order system

At natural angular frequency `5` and damping ratio `3 / 5`, so that `√(1 - ζ²) = 4 / 5`:

* every solution of the half-line problem agrees with the closed-form displacement there;
* the closed-form displacement exceeds one by `exp (-3π / 4)` at its first positive stationary
  point, and is largest there on the half-line.
-/

namespace ControlTheory.UnderdampedStep

-- `√(1 - (3 / 5)²) = 4 / 5`.
private theorem sqrt_one_sub_three_fifths_sq : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example (y u : ℝ → ℝ) (h : IsSolution 5 (3 / 5) y u) :
    Set.EqOn y (response (3 / 5 * 5) (frequency 5 (3 / 5))) (Set.Ici 0) :=
  ((solution_and_overshoot (by norm_num) (by norm_num) (by norm_num)).2.1 y u h).1

example : response (3 / 5 * 5) (frequency 5 (3 / 5)) (Real.pi / frequency 5 (3 / 5)) - 1 =
    Real.exp (-(3 * Real.pi / 4)) := by
  have h := (solution_and_overshoot (ω := 5) (ζ := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2
  rw [h, sqrt_one_sub_three_fifths_sq]
  congr 1
  ring

example : IsMaxOn (response (3 / 5 * 5) (frequency 5 (3 / 5))) (Set.Ici 0)
    (Real.pi / frequency 5 (3 / 5)) :=
  (solution_and_overshoot (ω := 5) (ζ := 3 / 5) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.1

end ControlTheory.UnderdampedStep
