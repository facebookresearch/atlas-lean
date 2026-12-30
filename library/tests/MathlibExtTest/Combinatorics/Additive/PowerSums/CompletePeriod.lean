/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PowerSums.CompletePeriod

open Finset MathlibExt.Combinatorics.Additive.PowerSums

-- A composite period, an aligned starting index, and a nontrivial character.
example (b : ℕ) (hb : 8 ∣ b) :
    ∑ j ∈ Ico b (b + 8), phase ((2 : ℝ) / 8 * prog 2 4 j) = 0 := by
  have hd : IsNilpotent ((4 : ℕ) : ZMod 8) := ⟨2, by decide⟩
  have h := progression_sum 2 hd hb 2
  rw [ite_eq_right (by decide : ((2 : ℤ) : ZMod 8) ≠ 0), mul_zero] at h
  simpa using h

-- The scale for squares need not be prime.
example (n : ℕ) : 1 + 2 ^ 2 * 4 * prog 2 4 n = (1 + 2 * 4 * n) ^ 2 :=
  rescale (k := 2) le_rfl 4 n
