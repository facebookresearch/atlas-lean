/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.RotatingFiber
import Mathlib.Tactic

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open scoped ContDiff

-- The four-dimensional determinant of a first-coordinate reflection is negative.
example (z : Coord 4) :
    (fderiv ℝ (fun w : Coord 4 => put (-w 0) (rest w)) z).det = -1 := by
  have h : ContDiffAt ℝ ∞ (fun w : Coord 4 => put (-w 0) (rest w)) z :=
    smooth_put (by fun_prop) (smooth_rest contDiffAt_id)
  have H := triangular_det (f := id) (d := -1) (h.differentiableAt (by simp))
    (differentiableAt_id) (fun w => Fin.tail_vecCons _ _) (by
      simp only [Matrix.cons_val_zero]
      exact (hasDerivAt_id' (z 0)).neg)
  simpa [ContinuousLinearMap.det] using H

-- A single nonzero complex multiplier takes both 1 and 2 off the real axis.
example : ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ ({0, 1} : Finset ℕ), (c * (x + 1 : ℂ)).im ≠ 0 := by
  exact choose_factor {0, 1} (fun x : ℕ => x + 1) (by simp)
