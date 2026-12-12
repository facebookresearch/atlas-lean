/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalSurfaceInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (x y : ℝ) (hx : x∈Set.Ioo (0:ℝ) (1/2)) (hy : y∈Set.Ioo (0:ℝ) (1/2)) (lt : x<y) :
    let Q := ProbabilityTheory.cdfQuantile (ProbabilityTheory.gaussianReal 0 1)
    let U := fun t => ProbabilityTheory.gaussianPDFReal 0 1 (Q t)
    U x+U (x+1/2)=U y+U (y+1/2) ↔ y=1/2-x := by
  intro Q U
  have h := (gaussian_interval_surface_inverse (1/2) (by norm_num)).2.2.1 x
    (by norm_num at hx ⊢; exact hx) y (by norm_num at hy ⊢; exact hy)
  rw [h]; constructor
  · rintro (e|e) <;> linarith
  · intro e; exact Or.inr (by linarith)
