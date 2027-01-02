/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.BinPacking.IrrevocablePrefixes

/-! Checks of irrevocable placements, repeated sizes, zero capacity, and the First Fit rule. -/

namespace CSLibExtTest.Algorithms.Lean.Online.BinPacking.IrrevocablePrefixes

open Cslib.Algorithms.Lean.Online.BinPacking

-- Three identical arrivals start distinct bins. Item 3 could fit any bin but selects
-- the first; zero still fits in that bin after its load has reached the capacity.
example : firstFit 10 [6, 6, 6, 3, 1, 0, 4] = [[6, 3, 1, 0], [6, 4], [6]] := by decide

example : firstFit 0 [] = [] ∧ firstFit 0 [0, 0, 0] = [[0, 0, 0]] := by decide

example : BinwiseExtends [[6], [6], [6]] [[6, 3, 1, 0], [6, 4], [6]] := by
  exact ⟨[[3, 1, 0], [4], []], [], rfl, rfl⟩

-- Check the two prefix laws through the promoted specification at an arbitrary
-- deterministic packing rule, then use its First Fit witness on the concrete prefix.
example (C : ℕ) (pack : List ℕ → List (List ℕ)) (alg :
    (deterministicOnlineBinPackingAlgorithm C).val.isAlgorithm pack) (xs ys : List ℕ)
    (fit : ∀ z ∈ xs ++ ys, z ≤ C) : BinwiseExtends (pack xs) (pack (xs ++ ys)) :=
  (deterministicOnlineBinPackingAlgorithm C).property.2.1 pack xs ys alg fit

example : binsWith (· = 6) (firstFit 10 ([6, 6, 6] ++ [3, 1, 0, 4])) =
    binsWith (· = 6) (firstFit 10 [6, 6, 6]) := by
  apply (deterministicOnlineBinPackingAlgorithm 10).property.2.2.1
  · exact (deterministicOnlineBinPackingAlgorithm 10).property.2.2.2.1
  · decide
  · decide

-- Capacity-feasibility does not imply pairwise overfullness: two singleton bins are a
-- valid packing of [1, 1], but they can be merged. They are not First Fit's output.
example : IsPacking [1, 1] 10 [[1], [1]] ∧ ¬ ([[1], [1]] : List (List ℕ)).Pairwise
    (JointlyOverfull 10) := by
  constructor
  · exact ⟨by decide, by simp⟩
  · simp [jointlyOverfull_iff_not_fit]

example : ([[6, 3, 1, 0], [6, 4], [6]] : List (List ℕ)).Pairwise (JointlyOverfull 10) :=
  firstFit_pair_loads_gt 10 [6, 6, 6, 3, 1, 0, 4]

-- Opening a fresh singleton on every arrival satisfies both prefix invariants but does
-- not have First Fit's pairwise load property. Thus that property is not part of the
-- abstract online specification.
private def singles (xs : List ℕ) : List (List ℕ) := xs.map (fun a => [a])

example (C : ℕ) : (deterministicOnlineBinPackingAlgorithm C).val.isAlgorithm singles := by
  apply ((deterministicOnlineBinPackingAlgorithm C).property.1 singles).mpr
  refine ⟨rfl, fun xs fit => ⟨?_, fun a _ => Or.inl (by simp [singles])⟩⟩
  rw [isPacking_iff]
  constructor
  · suffices (singles xs).flatten = xs by rw [this]
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [singles] using congrArg (x :: ·) (ih (fun z hz => fit z (by simp [hz])))
  · intro b hb; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; simpa using fit a ha

example : ¬ (singles [1, 1]).Pairwise (JointlyOverfull 10) := by
  simp [singles, jointlyOverfull_iff_not_fit]

end CSLibExtTest.Algorithms.Lean.Online.BinPacking.IrrevocablePrefixes
