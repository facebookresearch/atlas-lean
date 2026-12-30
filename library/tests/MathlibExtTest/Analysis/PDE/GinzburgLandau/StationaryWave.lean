/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.Analysis.PDE.GinzburgLandau.StationaryWave

open Complex MetaMathlibExt MathlibExt.Analysis.PDE.GinzburgLandau

example : stationaryWave 4 0 7 3 = 2 := by
  norm_num [stationaryWave_zero]

example : Function.Periodic (fun x => stationaryWave 2 1 x 3) (2 * Real.pi) := by
  simpa using (stationaryWave_periodic 2 1 3 (by norm_num)).2

example : Function.Periodic (fun x => stationaryWave 5 (-2) x 3) Real.pi := by
  simpa using (stationaryWave_periodic 5 (-2) 3 (by norm_num)).2

example : stationaryWave 2 1 0 3 ≠ stationaryWave 2 1 Real.pi 3 := by
  norm_num [stationaryWave, mul_comm I (Real.pi : ℂ), exp_pi_mul_I]

example : stationaryWave 2 1 3 4 ≠ 0 ∧ stationaryWave 2 1 3 9 = stationaryWave 2 1 3 4 := by
  have h := stationaryWave_solution 2 1 3 4 (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.1 9⟩

example :
    let A := stationaryWave 2 1
    deriv (A 3) 4 = 2 * A 3 4 + deriv (deriv (fun x => A x 4)) 3 -
      (‖A 3 4‖ ^ 2 : ℝ) * A 3 4 := by
  simpa using (stationaryWave_solution 2 1 3 4 (by norm_num) (by norm_num)).2.2

example :
    let f := fun q : Fin 2 → ℝ => (stationaryWave 2 1 (q 0) (q 1)).re
    partialDeriv f 1 ![0, 3] = 0 ∧ partialDeriv (partialDeriv f 0) 0 ![0, 3] = -1 := by
  simpa [stationaryWave, show (2 : ℝ) - 1 = 1 by norm_num] using
    stationaryWave_partialDeriv 2 1 reCLM ![0, 3]
