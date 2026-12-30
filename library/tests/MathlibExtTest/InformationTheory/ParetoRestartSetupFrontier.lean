/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ParetoRestartSetupFrontier
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- At setup cost two thirds the unique best timeout is two service-time units.
example (t : ℝ) (ht : 0<t) :
    let R := fun x : ℝ => (2/3+(∫ u in (0:ℝ)..x,1/(1+u)^2))/(1-1/(1+x)^2)
    R 2=R t ↔ t=2 := by
  intro R
  have h := ((pareto_restart_setup_frontier (2/3) (by norm_num)).2.2 t ht).2.2.2.2
  have z : Real.sqrt ((2/3:ℝ)*(2/3+2))=4/3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr; norm_num
  simpa only [z,show (2/3:ℝ)+4/3=2 by norm_num] using h
