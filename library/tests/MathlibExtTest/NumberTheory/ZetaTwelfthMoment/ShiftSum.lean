/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShiftSum

open MetaMathlibExt.ZetaTwelfthMoment

example : modes 0 = ∅ := by ext; simp [mem_modes]

example (N : ℕ) : ∑ m ∈ modes N, m = 0 := by
  rw [sum_modes]
  simp
