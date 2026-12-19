/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HellingerFisherPath

open InformationTheory MeasureTheory Real

-- Any one-coordinate amplitude moving from zero to one over unit time costs unit energy.
example (u g : ℝ → ℝ) (hg : Continuous g) (d : ∀ x, HasDerivAt u (g x) x)
    (l : u 0 = 0) (r : u 1 = 1) : 1 ≤ ∫ x in (0 : ℝ)..1, (g x)^2 := by
  have h := hellinger_fisher_path (a := 0) (b := 1) (by norm_num)
    (fun _ : Unit => u) (fun _ => g) (fun _ => d) (fun _ => hg)
  simp [l, r, intervalIntegral.integral_const_mul] at h
  linarith
