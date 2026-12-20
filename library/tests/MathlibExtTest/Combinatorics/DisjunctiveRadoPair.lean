/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DisjunctiveRadoPair

/-! # Tests for the disjunctive Rado number of two very negative right-hand sides -/

open MathlibExt.Combinatorics.DisjunctiveRadoWanted

-- `a = 3`, `m = 5`, `a' = 5`, `c₁ = -9 < -(5 + 3)(3 - 2) = -8`, so `a' - c₁ = 14`.

-- (4a): `c₁ - a' = -14 ≤ c₂ = -12`: the value is `(5 + 3) * 14 + 1 = 113`.
example : IsLeast (disjRadoSet 5 3 {-9, -12}) 113 := by
  simpa using (isLeast_disjRadoSet_pair 3 5 (-9) (-12) (by decide) (by decide) (by decide)
    (by decide) (by decide)).1 (by decide)

-- (4b): `7 * (-9) - 5 * 6 = -93 ≤ c₂ = -50 < -14`: the value is `(5 + 2) * 14 + 1 = 99`.
example : IsLeast (disjRadoSet 5 3 {-9, -50}) 99 := by
  simpa using (isLeast_disjRadoSet_pair 3 5 (-9) (-50) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.1 (by decide) (by decide)

-- (4c): `8 * (-9) - 5 * 7 = -107 < c₂ = -100 < -93`: the value is `5 + 100 + 1 = 106`.
example : IsLeast (disjRadoSet 5 3 {-9, -100}) 106 := by
  simpa using (isLeast_disjRadoSet_pair 3 5 (-9) (-100) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.2.1 (by decide) (by decide)

-- (4d): `c₂ = -110 ≤ -107`: the value is `113` again.
example : IsLeast (disjRadoSet 5 3 {-9, -110}) 113 := by
  simpa using (isLeast_disjRadoSet_pair 3 5 (-9) (-110) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.2.2 (by decide)
