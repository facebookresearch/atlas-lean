/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.UnivalentAnchorEstimate
import Mathlib.Tactic.NormNum

open Metric MeasureTheory Real
open scoped ComplexConjugate

example {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (closedBall 0 1)) (h0 : G 0 = 0)
    {C : ℝ} (hE : (∫ t in closedBall (0 : ℂ) 1, ‖deriv G t‖ ^ 2) / π ≤ 2 * (G 0).re + C)
    (u : ℂ) (hu : ‖u‖ < 1) (z : Fin 2 → ℂ) (hz : ∀ i, ‖z i - u‖ ≤ 10 * (1 - ‖u‖)) :
    ‖(Matrix.vandermonde fun i => conj (z i)).det‖ ^ 2 *
        (∏ _i : Fin 2, (rexp (G u).re * (1 - ‖u‖) ^ (1 / 2 : ℝ))) ≤
      ((42 ^ 2 : ℝ) ^ 2) ^ 2 * rexp (-Real.log (1 - 0) + (C - Real.log (1 - 0)) / (4 * (1 / 2))) :=
  Complex.norm_vandermonde_sq_mul_le hG h0 (by decide : 0 < 2) (u := fun _ => u)
    (fun _ => hu) hz (by norm_num) le_rfl (by simp : ‖(0 : ℂ)‖ ≤ 0) zero_lt_one hE
