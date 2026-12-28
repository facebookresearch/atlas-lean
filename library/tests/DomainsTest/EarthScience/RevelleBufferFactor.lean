/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.RevelleBufferFactor
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the Revelle buffer factor

The factor does not depend on which positive Henry constant is used to express `pCO₂`.
-/

open WantedExt.EarthScience

-- The same factor serves for the aqueous CO₂ convention (`H = 1`) and any other Henry constant.
example (K1 K2 Kw A0 C : ℝ) (hK1 : 0 < K1) (hK2 : 0 < K2) (hKw : 0 < Kw) (hC : 0 < C)
    (hdiff : DifferentiableAt ℝ (carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw)
      (Real.log C)) :
    logDeriv (fun t => carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw t / 1) (Real.log C) =
      logDeriv (fun t => carbonate_co2_at_log_dic K1 K2 Kw A0 hK1 hK2 hKw t / 30) (Real.log C) := by
  have h := (revelle_buffer_factor K1 K2 Kw A0 C hK1 hK2 hKw hC hdiff).2
  rw [← h 1 one_pos, ← h 30 (by norm_num)]
