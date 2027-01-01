/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.RealAxis

/-! # Nonvanishing at the center of the critical strip -/

example : riemannZeta (1 / 2) ≠ 0 := by
  simpa using MetaMathlibExt.Robin.zeta_ne_zero_real (x := 1 / 2) (by norm_num) (by norm_num)
