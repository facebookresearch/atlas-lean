/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorAuxiliary

open MetaMathlibExt.Somer

-- A negative denominator also gives a valid discreteness threshold.
example {K L : ℕ} (a : Fin K × Fin L → ℤ) (x : ℤ)
    (h : 2 ^ L * ‖evaluate a x (1 / 2)‖ < 1) : evaluate a x (1 / 2) = 0 := by
  apply evaluate_eq_zero_of_small a x (b := -2) (by decide) ⟨-1, by norm_num⟩
  simpa using h
