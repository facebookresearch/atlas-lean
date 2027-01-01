/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AsymmetricClockConfidenceWidth
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- Rates one and two at noncoverage exp(-2) force margins one and two for
-- every interval of total width three that achieves the coverage.
example (l r : ℝ) (width : l+r=3) :
    let tail := fun u v x : ℝ => ∫ t : ℝ in Ioi 0,v*exp (-v*t)*exp (-u*(t+x))
    tail 2 1 l+tail 1 2 r≤exp (-2) → l=1 ∧ r=2 := by
  intro tail risk
  have h := asymmetric_clock_confidence_width 1 2 (exp (-2)) (by norm_num) (by norm_num)
    ⟨exp_pos _, exp_lt_one_iff.mpr (by norm_num)⟩
  have z := (h.2.2.2.2 l r risk).2
  norm_num [log_exp] at z; exact z.mp width.symm
