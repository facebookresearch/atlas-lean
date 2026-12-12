/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourOffsetProjectionFloor
import Mathlib.Tactic

open InformationTheory Real

-- These two positive diagonal covariances and offsets give the same readings:
-- both yield three at absolute loading one and five at absolute loading three.
example : let R := fun a c g t : ℝ => g+sqrt (a+c*t^2)
    (R 7 2 0 (-3),R 7 2 0 (-1),R 7 2 0 1,R 7 2 0 3)=
      (R (5/2) (3/2) 1 (-3),R (5/2) (3/2) 1 (-1),R (5/2) (3/2) 1 1,R (5/2) (3/2) 1 3) := by
  intro R
  have h := (four_offset_projection_floor 7 0 2 0 (5/2) 0 (3/2) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr (Or.inr (by norm_num))
  simpa [R] using h
