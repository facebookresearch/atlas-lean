/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LaplaceDeadZoneOptimum
import Mathlib.Tactic

open Real MeasureTheory Set InformationTheory

-- At the best threshold, nudging the upper decoder from two to three costs
-- exactly half its tail mass parameter, 1/(2e), in squared error.
example :
    let R := fun c : ℝ => (∫ x in (0:ℝ)..1,exp (-x)*(((x-0)^2+(-x-0)^2)/2)) +
      exp (-1)/2*((∫ x : ℝ in Ioi 0,exp (-x)*(x+(1+(-2)))^2)+
        ∫ x : ℝ in Ioi 0,exp (-x)*(x+(1-c))^2)
    R 3-R 2=1/(2*exp 1) := by
  intro R
  have h := laplace_dead_zone_optimum.1 1 (-2) 0
  have a := h 3; have b := h 2
  change R 3=_ at a; change R 2=_ at b; rw [a,b,exp_neg]; ring
