/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StormerVerletSymmetry
import Mathlib.Tactic.NormNum

namespace MathlibExt.Analysis.Numerical

-- The forward step of the oscillator `q'' = -q` from `(2, 0)` with `h = 1`.
example : stormerVerlet (fun q : ℝ ↦ -q) 1 (2, 0) = (1, -(3 / 2)) := by
  apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]

-- Symmetry: the step with `h = -1` brings that output back to `(2, 0)`.
example : stormerVerlet (fun q : ℝ ↦ -q) (-1) (1, -(3 / 2)) = (2, 0) := by
  have hz : stormerVerlet (fun q : ℝ ↦ -q) 1 (2, 0) = (1, -(3 / 2)) := by
    apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]
  rw [← hz]
  exact (stormerVerlet_symmetric_and_reversible _ 1).2.1 (2, 0)

-- Reversibility: restarting from the output with reversed velocity returns to `(2, -0)`.
example : stormerVerlet (fun q : ℝ ↦ -q) 1 (1, 3 / 2) = (2, -0) := by
  have hz : stormerVerlet (fun q : ℝ ↦ -q) 1 (2, 0) = (1, -(3 / 2)) := by
    apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]
  simpa only [neg_neg] using
    (stormerVerlet_symmetric_and_reversible _ 1).2.2.2.2 2 0 1 (-(3 / 2)) hz

-- The same reversal checked directly, without the theorem.
example : stormerVerlet (fun q : ℝ ↦ -q) 1 (1, 3 / 2) = (2, 0) := by
  apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]

-- A nonlinear acceleration and a negative step: the step is still a bijection.
example : Function.Bijective (stormerVerlet (fun q : ℝ ↦ q ^ 3) (-2)) :=
  (stormerVerlet_symmetric_and_reversible _ _).1

-- The zero step is its own inverse.
example (f : ℝ → ℝ) (z : ℝ × ℝ) : stormerVerlet f (-0) (stormerVerlet f 0 z) = z :=
  (stormerVerlet_symmetric_and_reversible f 0).2.1 z

end MathlibExt.Analysis.Numerical
