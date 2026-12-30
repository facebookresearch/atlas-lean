/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LaplaceTripleLocationRisk
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- The unique optimum improves on both familiar estimators (by 4/81 over the median).
example : let E := fun f : ℝ → ℝ => ∫ x : ℝ in Ioi 0,exp (-x)*f x
    let R := fun w : ℝ => E (fun x => E (fun y => E (fun z =>
      ((1-w)*(x/3+y/3+z/3)+w*(x/3+y/2))^2)))/4+
      3*E (fun x => E (fun y => E (fun z => ((1-w)*(x+y-z)/3+w*x/2)^2)))/4
    R 1-R (5/9)=4/81 ∧ R (5/9)<R 0 := by
  intro E R
  have h (w : ℝ) : R w=191/324+(w-5/9)^2/4 := laplace_triple_location_risk.1 w
  rw [h 1,h (5/9),h 0]; norm_num
