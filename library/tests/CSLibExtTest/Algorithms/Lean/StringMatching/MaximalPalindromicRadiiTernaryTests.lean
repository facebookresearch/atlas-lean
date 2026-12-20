/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.MaximalPalindromicRadiiTernary

/-! # Tests for the ternary maximal-radius characterization -/

open Cslib.Algorithms.Lean.StringMatching

private def aba : List (Fin 3) := [0, 1, 0]

-- Exercise the ternary characterization through its public statement.
example : MathlibExt.Combinatorics.PalindromicRecurrentOutsidePWanted.IsPalindrome aba := by
  have hg := isGreatest_maximalPalindromicRadius aba 3
  have hr : maximalPalindromicRadius aba 3 = 1 := le_antisymm hg.1.1 (hg.2 (by decide))
  have h := (isGreatest_maximalPalindromicRadius_ternary aba 3).1
  rw [hr] at h
  exact h.2.2
