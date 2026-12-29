/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.FourSteps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.BoundedTernary

-- Four ones give columns (3,5), (2,3).
example (x : ℝ) (h : ((Cylinder.start 0).ones 4).Contains x) :
    |x - 3 / 5| ≤ 1 / 40 := by
  have h' := ((Cylinder.start 0).ones 4).dist_center h
  norm_num [Cylinder.ones, Cylinder.child, Cylinder.start, Cylinder.width, Cylinder.center] at h'
  exact h'

example (y : ℝ) (hy : y ≤ 0) : ((Cylinder.start 0).ones 4).Above y := by
  have h : (Cylinder.start 0).Above y := by
    norm_num [Cylinder.Above, Cylinder.start]
    linarith
  exact h.next.next.next.next
