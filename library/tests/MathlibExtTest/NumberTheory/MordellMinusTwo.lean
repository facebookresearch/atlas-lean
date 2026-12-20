/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MordellMinusTwo

open MetaMathlibExt

example {x y : ℤ} (h : y ^ 2 = x ^ 3 - 2) : y.natAbs = 5 := by
  obtain ⟨_, h | h⟩ := (mordell_sub_two_iff x y).mp h <;> simp [h]
