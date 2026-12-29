/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TriangularGapCorrectionIntegral
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- Compare the optimally debiased minimum with the midrange and the unadjusted minimum.
example : let R := fun f : ℝ → ℝ => 2*(∫ g in (0:ℝ)..1,∫ x in (0:ℝ)..(1-g),(x-f g)^2)
    R (fun _ => 1/3)=1/18 ∧ R (fun g => (1-g)/2)=1/24 ∧ R (fun _ => 0)=1/6 := by
  intro R
  have h := triangular_gap_correction_integral
  have a := h.2.2.1 (1/3); have b := h.1 (fun g => (1-g)/2) (by fun_prop); have c := h.2.2.1 0
  change R _=_ at a b c
  exact ⟨by rw [a]; norm_num,by rw [b]; simp,by rw [c]; norm_num⟩
