/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenQuarticDualCubicAffineBijection

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example : ∃ (x y : ℚ), y ^ 2 = x * (x ^ 2 - 4) ∧ x = 2 ∧ y = 0 := by
  obtain ⟨e,h,_⟩ := even_quartic_dual_cubic_affine_bijection 0 1 (by norm_num)
  let p : {v : ℚ × ℚ // v.1 ^ 2 = v.2 ^ 4 + 0 * v.2 ^ 2 + 1} := ⟨(1,0),by norm_num⟩
  have E := (e p).property.1; have F := h p
  refine ⟨(e p).val.1,(e p).val.2,by simpa using E,?_,?_⟩ <;> rw [F] <;> norm_num [p]
