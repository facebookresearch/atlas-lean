/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SignCharacter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt.NumberTheory.BoundedTernary

-- The first term equals one and the term at four cannot be negative.
example (ψ : SignCharacter) :
    |ψ.L 1 - 1| ≤ ψ.q ∧ 0 ≤ ψ.value 4 := by
  constructor
  · have h := ψ.remainder ψ.bounded zero_lt_one 1
    norm_num [series, SignCharacter.value_one] at h
    convert h using 1
    ring
  · rw [show 4 = 2 * 2 by decide, ψ.value_mul]
    exact mul_self_nonneg _
