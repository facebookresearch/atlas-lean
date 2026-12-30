/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.AlternatingValence
import Mathlib.Tactic

open AlternatingValence MathlibExt.Analysis.HaymanSphericalAreaRatioWanted

-- A point of tangency does not belong to the open observation disk.
example : 0 ∉ grid 120 (threshold 0 (5 / 3)) := by
  norm_num [grid, angle, threshold, radius]

-- Adjacent rings use opposite target values.
example : target 0 = -1 ∧ target 1 = 1 := by norm_num [target]

example : meromorphicOrderAt (fun z => witness z - target 0) (center 0) =
    (degree 0 : WithTop ℤ) := order_center rfl

example : meromorphicOrderAt (fun z => witness z - target 1) (site 0 (degree 0) 0) = 1 :=
  order_site (by decide) 0

example : ¬ conjecture := conjecture_refuted
