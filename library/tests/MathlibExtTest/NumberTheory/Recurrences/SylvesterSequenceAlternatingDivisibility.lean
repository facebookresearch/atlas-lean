/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceAlternatingDivisibility
import Mathlib.Data.Int.ModEq

/-! # Tests for alternating divisibility of Sylvester numbers -/

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

-- Starting at `S₂ = 7`, both signs occur modulo `7² + 1 = 50`.
example : (sylvesterNumber 3 : ℤ) % 50 = 43 := by
  have h : (-7 : ℤ) ≡ (sylvesterNumber 3 : ℤ) [ZMOD 50] :=
    Int.modEq_iff_dvd.mpr (sylvester_sq_add_one_dvd_sub 2 3 (by decide) (by decide))
  exact h.symm

example : (sylvesterNumber 4 : ℤ) % 50 = 7 := by
  have h : (7 : ℤ) ≡ (sylvesterNumber 4 : ℤ) [ZMOD 50] :=
    Int.modEq_iff_dvd.mpr (sylvester_sq_add_one_dvd_sub 2 4 (by decide) (by decide))
  exact h.symm
