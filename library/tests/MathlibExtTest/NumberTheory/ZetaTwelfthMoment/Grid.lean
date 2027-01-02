/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Grid

open MetaMathlibExt.ZetaTwelfthMoment

-- The second parent has children two and three, not one and two.
example (T G : ℝ) : cell T (2 * G) 1 = cell T G 2 + cell T G 3 := cell_split T G 1

example (T A G : ℝ) : bad T A G 0 = ∅ := by simp [bad]
