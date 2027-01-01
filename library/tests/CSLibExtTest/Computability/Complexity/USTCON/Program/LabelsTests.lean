/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Labels
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Labels

/-! Tests for labels as numbers and label sequences as digits in base `d²`. -/

namespace Cslib.Complexity.USTCON.Program.LabelsTests

open MathlibExt.Combinatorics Cslib.Complexity.USTCON.Program

#guard (finProdFinEquiv ((1, 2) : Fin 3 × Fin 3)).val = 5
#guard labOfNum (d := 3) (by decide) 5 = (1, 2)
#guard ∀ p : Fin 3 × Fin 3, labOfNum (d := 3) (by decide) (finProdFinEquiv p).val = p
#guard (List.range 9).all fun r => (finProdFinEquiv (labOfNum (d := 3) (by decide) r)).val == r
#guard digitLabels (d := 2) (by decide) 3 (1 + 4 * 2 + 16 * 3) = [(0, 1), (1, 0), (1, 1)]
#guard labelsNum 2 [(0, 1), (1, 0), (1, 1)] = 1 + 4 * 2 + 16 * 3
#guard ∀ ls ∈ labelLists (allLabels 2) 2,
  digitLabels (d := 2) (by decide) 2 (labelsNum 2 ls) = ls

-- `any_labelLists_iff` on a test that holds for exactly one label sequence of length `2`.
#guard (labelLists (allLabels 2) 2).any (fun ls => decide (ls = [(1, 0), (0, 1)])) =
  decide (∃ u < (2 * 2) ^ 2, digitLabels (d := 2) (by decide) 2 u = [(1, 0), (0, 1)])
#guard (labelLists (allLabels 2) 2).any (fun ls => decide (ls.length = 3)) =
  decide (∃ u < (2 * 2) ^ 2, (digitLabels (d := 2) (by decide) 2 u).length = 3)

end Cslib.Complexity.USTCON.Program.LabelsTests

#print axioms Cslib.Complexity.USTCON.Program.finProdFinEquiv_labOfNum
#print axioms Cslib.Complexity.USTCON.Program.labOfNum_finProdFinEquiv
#print axioms Cslib.Complexity.USTCON.Program.digitLabels_labelsNum
#print axioms Cslib.Complexity.USTCON.Program.any_labelLists_iff
