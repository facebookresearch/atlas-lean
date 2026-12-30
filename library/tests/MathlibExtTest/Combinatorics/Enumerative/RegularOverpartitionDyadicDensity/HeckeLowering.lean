/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.HeckeLowering

open MetaMathlibExt.RegularOverpartitionDyadicDensity PowerSeries

local notation "S" => PowerSeries (ZMod 2)

-- Both branches occur in the image of X³.
example : heckeModTwo 3 (X ^ 3) = X + X ^ 9 := by
  ext n
  rw [coeff_heckeModTwo, map_add, coeff_X, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  split_ifs <;> first | rfl | omega

-- The constant generator is fixed by even extraction. No weight-zero lift is needed.
example (f : S) (hf : f ∈ powerSpan 1 1) : heckeModTwo 5 f = 0 := by
  have h : heckeModTwo 5 1 = 0 := by
    ext n
    rw [coeff_heckeModTwo, coeff_one, coeff_one, map_zero]
    by_cases hn : n = 0
    · simp [hn, CharTwo.add_self_eq_zero]
    split_ifs <;> first | rfl | omega
  have low := heckeModTwo_lowers (p := 5) (by decide) 1
    (by intro n; simp [coeff_one]) h (by intros; simp [h]) 0 hf
  simpa [powerSpan] using low
