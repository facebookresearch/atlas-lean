/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.ForbiddenRun
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- The endpoint 233 / 377 after twelve ones is the root at t = 305.
example : OddSplit 93025 := by
  let p : RootDatum 93025 :=
    ⟨377, 72, -233, by decide, by decide, ⟨-55, 144, by decide⟩⟩
  let M := (Cylinder.start 0).child 0
  apply Cylinder.oddSplit_of_eleven p M (t := 305) (R := 2)
    (by norm_num) (by norm_num) (by norm_num)
  · norm_num [RootDatum.InBand, p]
  · norm_num [M, Cylinder.width, Cylinder.child, Cylinder.start]
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    have h : (M.ones 11).A = 144 ∧ (M.ones 11).B = 89 ∧
        (M.ones 11).C = 233 ∧ (M.ones 11).D = 144 := by decide
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    norm_num [p, RootDatum.root]
