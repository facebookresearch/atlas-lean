/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RepetitionMajority

open Cslib.CodingTheory Cslib.Complexity.BPPAmplification

-- With three repetitions the two error terms are exactly two flips and exactly three flips.
example (b : Bool) (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (BoundedDistanceBSC.bscMeasure 3 p h₀ h₁).real
      {e | majority (fun i ↦ if e i = 0 then b else !b) ≠ b} =
      3 * p ^ 2 * (1 - p) + p ^ 3 := by
  rw [repetition_majority_error (by decide)]
  norm_num [ProbabilityTheory.binomTail, show Finset.Icc 2 3 = {2, 3} by decide, Nat.choose]
