/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalCubesSumTwo

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

open MetaMathlibExt

example : (1 : ℚ) ^ 3 + 1 ^ 3 = 2 := (rat_cube_add_cube_eq_two_iff 1 1).mpr ⟨rfl, rfl⟩

-- The homogeneous corollary needs the nonzero-middle-term hypothesis.
example {a b c : ℚ} (hb : b ≠ 0) (h : a ^ 3 + c ^ 3 = 2 * b ^ 3) : a = b ∧ c = b := by
  obtain ⟨ha, hc⟩ := (rat_cube_add_cube_eq_two_iff (a / b) (c / b)).mp
    (by rw [div_pow, div_pow, ← add_div, h]; field_simp)
  exact ⟨(div_eq_one_iff_eq hb).mp ha, (div_eq_one_iff_eq hb).mp hc⟩
