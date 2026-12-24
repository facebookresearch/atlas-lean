/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Pharmacokinetics.PositiveBilinearTherapy
import Mathlib.Tactic.NormNum

/-! # Checks for the scalar nonattainment example -/

open Filter PositiveBilinearTherapy

-- Even an unbounded state path contributes no output energy when the state weight is zero.
example : (⨆ d : Bool, limsup (fun T : ℝ ↦
    (∫ t in (0 : ℝ)..T, 0 * (if d then t else -t) ^ 2 + (1 / 2 : ℝ) ^ 2) / T) atTop) =
    1 / 4 := by
  simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
    zeroStateWeight_gain_eq (fun (d : Bool) (t : ℝ) ↦ if d then t else -t) (1 / 2)

-- The boundary control has zero cost but a zero eigenvalue, so is not a feasible constant.
example : ¬ ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitz := by
  intro h
  have hmem : ((0 : ℝ) : ℂ) ∈ spectrum ℂ
      (((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.spectrum_smul_one]
    exact Set.mem_singleton _
  have hneg := h _ hmem
  norm_num at hneg
