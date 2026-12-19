/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PlanarSectionInverseRadius
import Mathlib.Tactic

open Finset Real MeasureTheory InformationTheory

-- A radius-two population trimmed at half its radius has the log-three constant.
example : (∫ u in (0:ℝ)..1/2,(1/(2*sqrt (1-u^2)))^2)=log 3/8 := by
  have h := (planar_section_inverse_radius (ι:=Fin 1) (fun _ => (1:ℝ)) (fun _ => (2:ℝ))
    (by simp) (by intro i; norm_num) (by intro i; norm_num)).1 (1/2) (by constructor <;> norm_num)
  have e := h.2
  norm_num at e ⊢
  linarith only [e]
