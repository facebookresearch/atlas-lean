/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexThreeSupportCases

/-!
# Tests for cases (i)–(vii) of the three-supported classification

The theorem gives explicit reflexive weight lists with the integer decomposition property for
three of the types that the source proves directly from its floor criterion: type (iii) at
`x = (1, 1, 2)`, type (vi) at `x = (2, 1, 3)` and type (vii) at `x = (1, 2, 1)`.

## References

* [Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices* (Theorem 9,
  pp. 9–10)][braun2024integer]
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexThreeSupportCases

open MetaMathlibExt

private def typeThreeMultiplicity : Fin 3 → ℕ := ![1, 1, 2]
private def typeSixMultiplicity : Fin 3 → ℕ := ![2, 1, 3]
private def typeSevenMultiplicity : Fin 3 → ℕ := ![1, 2, 1]

example : expandSupport (threeSupportFamily 2 0 0 typeThreeMultiplicity) typeThreeMultiplicity =
    [6, 7, 14, 14] := by decide

example : expandSupport (threeSupportFamily 5 0 0 typeSixMultiplicity) typeSixMultiplicity =
    [20, 20, 164, 205, 205, 205] := by decide

example : expandSupport (threeSupportFamily 6 0 0 typeSevenMultiplicity) typeSevenMultiplicity =
    [2, 6, 6, 15] := by decide

/-- Type (iii): `6` divides neither `7` nor `14`, and `7` divides `14`. -/
example : IsReflexive (weightedSimplexList [6, 7, 14, 14]) ∧
    HasIDP (weightedSimplexList [6, 7, 14, 14]) :=
  first_seven_three_supported_families_are_idp typeThreeMultiplicity (by decide) 2

/-- Type (vi): no support value divides another. -/
example : IsReflexive (weightedSimplexList [20, 20, 164, 205, 205, 205]) ∧
    HasIDP (weightedSimplexList [20, 20, 164, 205, 205, 205]) :=
  first_seven_three_supported_families_are_idp typeSixMultiplicity (by decide) 5

/-- Type (vii): `2` divides `6`, and `15` is divisible by neither. -/
example : IsReflexive (weightedSimplexList [2, 6, 6, 15]) ∧
    HasIDP (weightedSimplexList [2, 6, 6, 15]) :=
  first_seven_three_supported_families_are_idp typeSevenMultiplicity (by decide) 6

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexThreeSupportCases
