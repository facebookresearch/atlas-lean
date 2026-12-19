/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.InformationTheory.SegmentationEntropy

/-! # Clients of the time-counted boundary scan -/

namespace Cslib.Algorithms.Lean.SegmentationEntropy.Tests

open Composition Composition.Segmentation

private abbrev p : Composition 4 := ⟨[1, 3], by simp +decide, rfl⟩
private abbrev q : Composition 4 := ⟨[2, 2], by simp +decide, rfl⟩

private theorem offsetScan : scan p q = ⟨[1, 2, 4], (3, 4)⟩ := by
  apply TimeM.ext <;> decide +kernel
private theorem equalScan : scan p p = ⟨[1, 4], (2, 4)⟩ := by
  apply TimeM.ext <;> decide +kernel
private theorem emptyScan : scan (ones 0) (ones 0) = ⟨[], (0, 0)⟩ := by
  apply TimeM.ext <;> decide +kernel
private theorem smallestScan : scan (ones 1) (single 1 (by decide)) = ⟨[1], (1, 2)⟩ := by
  apply TimeM.ext <;> decide +kernel
private theorem singletonScan : scan (ones 4) (single 4 (by decide)) = ⟨[1, 2, 3, 4], (4, 5)⟩ := by
  apply TimeM.ext <;> decide +kernel

private theorem unequalTerminal : (merge [1] [2]).ret = [1] ∧ (merge [1] [2]).time = (1, 1) := by
  decide +kernel

private theorem evaluateSeven : (evaluate p q).time = 7 := by
  rw [(evaluate_correct p q).2]
  have he : (refinement p q).blocks = [1, 1, 2] := by
    rw [← scan_gaps _ _ (by decide), offsetScan]
    rfl
  change (refinement p q).blocks.length + 2 + 2 = 7
  rw [he]
  rfl

private theorem emptyEvaluation : evaluate (ones 0) (ones 0) = ⟨(0, 0), 0⟩ := by
  rw [evaluate, emptyScan]
  apply TimeM.ext <;> simp [ones, gapsFrom, weightedPass]

private theorem unnormalizedInput : (weightedPass 1 [2]).ret < 0 := by
  simp [weightedPass, Real.negMulLog, Real.log_pos one_lt_two]

end Cslib.Algorithms.Lean.SegmentationEntropy.Tests
