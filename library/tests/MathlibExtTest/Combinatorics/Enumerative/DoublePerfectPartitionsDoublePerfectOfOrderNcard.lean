/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectOfOrderNcard

/-! # Counts for the three residue classes at order two -/

open MetaMathlibExt

-- At `N = 3r + 2`, the two quotient arguments are 2 and 1.
example : ({l | IsDoublePerfectOfOrder 2 8 l}.ncard : ℤ) = 2 := by
  rw [doublePerfectOfOrder_ncard (r := 2) (N := 8) (hr := by decide) (hN := by decide)]
  decide

-- The residue `-1` first occurs in the allowed range at `N = 4r + 3`.
example : ({l | IsDoublePerfectOfOrder 2 11 l}.ncard : ℤ) = 3 := by
  rw [doublePerfectOfOrder_ncard (r := 2) (N := 11) (hr := by decide) (hN := by decide)]
  decide

-- The lower endpoint lies in neither exceptional residue class.
example : ({l | IsDoublePerfectOfOrder 2 6 l}.ncard : ℤ) = 2 := by
  rw [doublePerfectOfOrder_ncard (r := 2) (N := 6) (hr := by decide) (hN := by decide)]
  decide
