/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedResidueGapSquares

open MathlibExt.NumberTheory.ReducedResidueGapSquaresErdosProblem220Wanted

example : sortedTotatives 1 = [] := by simp [sortedTotatives]

example : sumSquaredGaps (sortedTotatives 2) = 0 := by
  have he : (Finset.Ico 1 2).filter (fun j => Nat.Coprime j 2) = {1} := by decide +kernel
  rw [sortedTotatives, he]
  simp [sumSquaredGaps]

private theorem sortedTen : sortedTotatives 10 = [1, 3, 7, 9] := by
  have he : (Finset.Ico 1 10).filter (fun j => Nat.Coprime j 10) =
      [1, 3, 7, 9].toFinset := by decide +kernel
  rw [sortedTotatives, he, List.toFinset_sort _ (by decide)]
  decide

example : sumSquaredGaps (sortedTotatives 10) = 24 := by rw [sortedTen]; decide

example : sumSquaredGaps [5, 1, 4] = 9 := by decide

example : reducedResidueSquaredGapsBound := reducedResidueSquaredGapsBound_holds
