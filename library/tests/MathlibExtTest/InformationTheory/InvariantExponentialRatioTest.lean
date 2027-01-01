/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InvariantExponentialRatioTest
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- Against a fourfold rate ratio, the reference-clock half-time cutoff has
-- size one third and power two thirds for every common positive scale.
example (l : ℝ) (hl : 0 < l) :
    let F := fun (r t : ℝ) => ∫ y : ℝ in Ioi 0, l*exp (-l*y)*(1-exp (-(r*l*t)*y))
    F 1 (1/2)=1/3 ∧ F 4 (1/2)=2/3 ∧ ∀ t≥0,F 4 t-F 1 t=1/3 ↔ t=1/2 := by
  intro F
  have h := invariant_exponential_ratio_test 4 (by norm_num)
  have a := h.1 1 l (1/2) one_pos hl (by norm_num)
  have b := h.1 4 l (1/2) (by norm_num) hl (by norm_num)
  change F 1 (1/2)=_ at a; change F 4 (1/2)=_ at b
  refine ⟨by rw [a]; norm_num,by rw [b]; norm_num,?_⟩
  intro t ht; have best := (h.2.2 l hl).2 t ht
  change F 4 t-F 1 t=_ ↔ t=_ at best; norm_num at best; exact best
