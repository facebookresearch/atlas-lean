/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Instrumentation.SwitchingPhaseSensitiveDetector

@[expose] public section

open Real MeasureTheory
open PhyslibExt.Instrumentation.SwitchingPhaseSensitiveDetector

namespace PhyslibExtTest.Instrumentation.SwitchingPhaseSensitiveDetector

/-- At the half period `t = T / 2` the square wave has switched to `-1`, for `ω = 1`. -/
example : (if Int.fract ((2 * π / 1 / 2) / (2 * π / 1)) < 1 / 2 then (1 : ℝ) else -1) = -1 :=
  (switchingDetector_output (ω := 1) one_pos (N := 1) le_rfl).2.1 0 _ (by simp) (by
    simp only [Int.cast_zero, zero_add, one_mul]
    linarith [pi_pos])

/-- For `ω = 1` over two periods, the third harmonic at zero phase passes with weight `1 / 3`
of the fundamental: the output is `2 V / (3 π)`. -/
example (V : ℝ) :
    1 / ((2 : ℕ) * (2 * π / 1)) * ∫ t in (0 : ℝ)..(2 : ℕ) * (2 * π / 1),
        (if Int.fract (t / (2 * π / 1)) < 1 / 2 then (1 : ℝ) else -1) *
          (V * sin (((3 : ℕ) : ℝ) * 1 * t + 0)) = 2 * V / (3 * π) := by
  refine (((switchingDetector_output (ω := 1) one_pos (N := 2) (by norm_num)).2.2.2.1
    3 (by norm_num) V 0).2.1 (by decide)).trans ?_
  rw [cos_zero]
  push_cast
  ring

/-- For `ω = 1` over one period, the even harmonic `V sin (2 t + ψ)` is rejected. -/
example (V ψ : ℝ) :
    1 / ((1 : ℕ) * (2 * π / 1)) * ∫ t in (0 : ℝ)..(1 : ℕ) * (2 * π / 1),
        (if Int.fract (t / (2 * π / 1)) < 1 / 2 then (1 : ℝ) else -1) *
          (V * sin (((2 : ℕ) : ℝ) * 1 * t + ψ)) = 0 :=
  ((switchingDetector_output (ω := 1) one_pos (N := 1) le_rfl).2.2.2.1
    2 (by norm_num) V ψ).2.2 (by decide)

/-- For `ω = 1` over one period, the quadrature channel turns `V sin (t + π / 2)` into
`2 V / π`. -/
example (V : ℝ) :
    1 / ((1 : ℕ) * (2 * π / 1)) * ∫ t in (0 : ℝ)..(1 : ℕ) * (2 * π / 1),
        (if Int.fract ((t + 2 * π / 1 / 4) / (2 * π / 1)) < 1 / 2 then (1 : ℝ) else -1) *
          (V * sin (1 * t + π / 2)) = 2 * V / π := by
  refine ((switchingDetector_output (ω := 1) one_pos (N := 1) le_rfl).2.2.2.2.2.2.2.1
    V (π / 2)).trans ?_
  rw [sin_pi_div_two, mul_one]

/-- For `ω = 1` over three periods, the sinusoidal reference `2 sin t` rejects the constant
input `V sin ψ`, the case `m = 0`. -/
example (V ψ : ℝ) :
    1 / ((3 : ℕ) * (2 * π / 1)) * ∫ t in (0 : ℝ)..(3 : ℕ) * (2 * π / 1),
        2 * sin (1 * t) * (V * sin (((0 : ℕ) : ℝ) * 1 * t + ψ)) = 0 :=
  (switchingDetector_output (ω := 1) one_pos (N := 3) (by norm_num)).2.2.2.2.2.2.2.2.2.2.2
    0 (by norm_num) V ψ

end PhyslibExtTest.Instrumentation.SwitchingPhaseSensitiveDetector
