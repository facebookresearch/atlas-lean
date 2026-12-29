/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.Geometric

open MetaMathlibExt.ZetaTwelfthMoment

example (G : ℝ) (j : ℕ) : scale G (j + 1) = 2 * scale G j := by
  rw [scale, scale, pow_succ]
  ring
