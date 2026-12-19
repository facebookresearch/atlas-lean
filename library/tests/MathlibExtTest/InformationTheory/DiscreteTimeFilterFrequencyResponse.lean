/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscreteTimeFilterFrequencyResponse
import Mathlib.Tactic

/-!
# Tests for frequency responses of discrete-time filters

* The one-pole filter with $a = 1/2$: its impulse response starts $0, 1/2, 1/4$, its dc gain is
  $1$, $|H(e^{i\pi})|^2 = 1/9$, and $|H|^2$ decreases on $[0, \pi]$.
* The convolution computed by the eigenfunction theorem is main's `intConv`.
* The two-tap moving average: $H(0) = 1$ and $H(1/2) = 0$, its only zero in $(0, 1)$.
-/

namespace MathlibExtTest.InformationTheory.DiscreteTimeFilterFrequencyResponse

open MathlibExt.InformationTheory.DiscreteTimeFilters
open MathlibExt.Analysis.Fourier.DiscreteTimeFourier
open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution (intConv)
open scoped Real lp

-- The one-pole filter with `a = 1 / 2`.
example : ∃ x : ℓ¹(ℤ, ℂ), x 0 = 0 ∧ x 1 = 1 / 2 ∧ x 2 = 1 / 4 ∧
    dtft x ((0 : ℝ) : UnitAddCircle) = 1 ∧
    ‖dtft x ((π / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2 = 1 / 9 ∧
    StrictAntiOn (fun θ : ℝ => ‖dtft x ((θ / (2 * π) : ℝ) : UnitAddCircle)‖ ^ 2)
      (Set.Icc 0 π) := by
  obtain ⟨-, -, x, hx, -, h1, -, hpi, hanti, -⟩ :=
    onePoleFilter_frequencyResponse (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  refine ⟨x, ?_, ?_, ?_, h1, ?_, hanti (by norm_num)⟩
  · rw [hx]
    norm_num
  · rw [hx]
    norm_num
  · rw [hx]
    norm_num
  · rw [hpi]
    norm_num

-- The series of the eigenfunction theorem is main's `intConv`.
example (h : ℓ¹(ℤ, ℂ)) (ν : ℝ) (n : ℤ) :
    intConv h (fun m : ℤ => Complex.exp (2 * π * Complex.I * ν * m)) n =
      dtft h (ν : UnitAddCircle) * Complex.exp (2 * π * Complex.I * ν * n) :=
  (complexExp_eigenfunctions_and_movingAverage.1 h ν n).2

-- The two-tap moving average: `H(0) = 1`, and `1 / 2` is its zero in `(0, 1)`.
example : ∃ x : ℓ¹(ℤ, ℂ), dtft x (((0 : ℤ) : ℝ) : UnitAddCircle) = 1 ∧
    dtft x ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
  obtain ⟨x, -, -, -, hint, hzero⟩ :=
    complexExp_eigenfunctions_and_movingAverage.2.2 2 (by norm_num)
  refine ⟨x, hint 0, (hzero (1 / 2) ⟨by norm_num, by norm_num⟩).2 ⟨1, by norm_num, by norm_num,
    by norm_num⟩⟩

end MathlibExtTest.InformationTheory.DiscreteTimeFilterFrequencyResponse
