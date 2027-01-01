/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.PotentialVorticity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

open PotentialVorticity MathlibExt.Probability.FokkerPlanck

-- Meridional motion sees the full gradient of planetary vorticity.
example (x : X) : D 0 1 0 (lat 2 3) x = 3 := by
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have hf := (hasFDerivAt_const (2 : ℝ) x).fun_add ((hasFDerivAt_const (3 : ℝ) x).fun_mul hy)
  have df : fderiv ℝ (lat 2 3) x = _ := hf.fderiv
  norm_num [D, pderiv, df, Pi.single_apply]

-- The velocity (z, x, y) has curl (1, 1, 1). All three partials of θ = x + y + z contribute.
example (x : X) :
    q (fun y => y 2) (fun y => y 0) (fun y => y 1) 0 (fun y => y 0 + y 1 + y 2) x = 3 := by
  have d (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have dθ := ((d 0).fun_add (d 1)).fun_add (d 2)
  norm_num [q, curlX, curlY, curlZ, pderiv, dθ.fderiv, (d 0).fderiv, (d 1).fderiv,
    (d 2).fderiv, Pi.single_apply]

-- Uniform ascent with B(z) = z, b = −t and p = −tz. The vertical pressure gradient is b,
-- not B + b, and the vertical derivative of total buoyancy makes q equal to f rather than zero.
example (x : X) (hx : 0 < x 3) :
    let b : F := fun y => -y 3
    let Q := q 0 0 1 (lat 2 3) (reference id + b)
    Q x = 2 + 3 * x 1 ∧ D 0 0 1 Q x = 0 := by
  intro b Q
  let p : F := fun y => -y 3 * y 2
  have ht (y : X) := (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) y).fun_neg
  have hz (y : X) := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) y
  have hp (y : X) : fderiv ℝ p y = _ := ((ht y).fun_mul (hz y)).fderiv
  constructor
  · have hθ : fderiv ℝ (reference id + b) x = _ := ((hz x).add (ht x)).fderiv
    norm_num [Q, q, curlX, curlY, curlZ, lat, pderiv, hθ, Pi.single_apply, fderiv_one]
  · refine ertel {y | 0 < y 3} (isOpen_lt continuous_const (continuous_apply _))
      2 3 0 0 1 p b id contDiffOn_const contDiffOn_const contDiffOn_const
      (by unfold p; fun_prop) (by unfold b; fun_prop) (fun _ _ => contDiffAt_id)
      (by simp) hx ?_ ?_ ?_ ?_ ?_
    all_goals
      intro y _
      norm_num [D, pderiv, b, hp y, (ht y).fderiv, Pi.single_apply, fderiv_one]
