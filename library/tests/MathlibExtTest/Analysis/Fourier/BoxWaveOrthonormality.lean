/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.Fourier.BoxWaveOrthonormality

/-!
# Tests for Fourier waves in a periodic box

Instances of `MathlibExt.Analysis.Fourier.boxWave_orthonormal` in a box of side $L > 0$:

* the normalized wave of the momentum $(2\pi/L)(1, 0, -2)$ has norm one;
* the normalized waves of the momenta $(2\pi/L)(1, 0, 0)$ and $0$ are orthogonal;
* at zero momentum the unnormalized integral is the volume $L^3$ of the box.
-/

open MeasureTheory Set Real MathlibExt.Analysis.Fourier

/-- The normalized wave of momentum $(2\pi/L)(1, 0, -2)$ has norm one in the box of side $L$. -/
example {L : ℝ} (hL : 0 < L) :
    ∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
      starRingEnd ℂ ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((∑ m, (2 * π * (![1, 0, -2] : Fin 3 → ℤ) m / L) * x m : ℝ) : ℂ))) *
        ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((∑ m, (2 * π * (![1, 0, -2] : Fin 3 → ℤ) m / L) * x m : ℝ) : ℂ))) = 1 := by
  rw [(boxWave_orthonormal hL ![1, 0, -2] ![1, 0, -2]).1]
  simp

/-- The normalized waves of momenta $(2\pi/L)(1, 0, 0)$ and $0$ are orthogonal in the box of side
$L$. -/
example {L : ℝ} (hL : 0 < L) :
    ∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
      starRingEnd ℂ ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((∑ m, (2 * π * (![1, 0, 0] : Fin 3 → ℤ) m / L) * x m : ℝ) : ℂ))) *
        ((((√(L ^ 3))⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((∑ m, (2 * π * (0 : Fin 3 → ℤ) m / L) * x m : ℝ) : ℂ))) =
      0 := by
  have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  rw [(boxWave_orthonormal hL ![1, 0, 0] 0).1]
  simp [hne]

/-- At zero momentum the unnormalized integral is the volume $L^3$ of the box. -/
example {L : ℝ} (hL : 0 < L) :
    ∫ x in univ.pi (fun _ : Fin 3 => Ico (0 : ℝ) L),
      Complex.exp (Complex.I *
        ((∑ m, (2 * π * (0 : Fin 3 → ℤ) m / L - 2 * π * (0 : Fin 3 → ℤ) m / L) * x m : ℝ) :
          ℂ)) = ((L ^ 3 : ℝ) : ℂ) := by
  rw [(boxWave_orthonormal hL 0 0).2]
  simp
