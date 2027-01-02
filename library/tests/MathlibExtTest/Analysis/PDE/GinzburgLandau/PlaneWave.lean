/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.Analysis.PDE.GinzburgLandau.PlaneWave

open Complex MetaMathlibExt MathlibExt.Analysis.ODE.DelayInstability
open MathlibExt.Analysis.PDE.GinzburgLandau

example : frequency 5 2 1 1 = -2 := by norm_num [frequency]

-- Positive imaginary velocity when the frequency is negative.
example : deriv (planeWave 5 2 1 1 0) 0 = 4 * I := by
  rw [planeWave_time_eq_expSolution, (hasDerivAt_expSolution _ _ _).deriv]
  norm_num [planeWave, frequency, smul_eq_mul]
  ring

example :
    let A := planeWave 5 2 1 1
    deriv (A 0) 0 = 5 * A 0 0 + (1 + I * 2) * deriv (deriv (fun x => A x 0)) 0 -
      (1 - I) * (‖A 0 0‖ ^ 2 : ℝ) * A 0 0 := by
  simpa using planeWave_solution 5 2 1 1 0 0 (by norm_num) (by norm_num)

example : partialDeriv (fun p => (planeWave 5 2 1 1 (p 0) (p 1)).im) 1 ![0, 0] =
    (deriv (planeWave 5 2 1 1 0) 0).im :=
  (planeWave_partialDeriv 5 2 1 1 imCLM ![0, 0]).1

example :
    let f := fun p : Fin 2 → ℝ => (planeWave 5 2 1 1 (p 0) (p 1)).re
    partialDeriv (partialDeriv f 0) 0 ![1, 2] =
      (deriv (deriv (fun x => planeWave 5 2 1 1 x 2)) 1).re :=
  (planeWave_partialDeriv 5 2 1 1 reCLM ![1, 2]).2

example : frequency 2 3 4 0 = -8 ∧ planeWave 2 3 4 0 7 1 = planeWave 2 3 4 0 0 1 := by
  have h := planeWave_zero 2 3 4 7 1
  norm_num at h
  exact h
