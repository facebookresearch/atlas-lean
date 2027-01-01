/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Rows

open MetaMathlibExt.ZetaTwelfthMoment

-- The same spacing applies when the second index is smaller than the first.
example (y : ℝ) {G : ℝ} (hG : 0 < G) : |height y G 2 - height y G 4| = 2 * G := by
  rw [height_distance y hG]
  norm_num
