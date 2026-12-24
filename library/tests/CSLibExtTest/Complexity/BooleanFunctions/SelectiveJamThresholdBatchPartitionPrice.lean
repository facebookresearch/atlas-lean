/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SelectiveJamThresholdBatchPartitionPrice
public meta import CSLibExt.Complexity.BooleanFunctions.SelectiveJamThresholdBatchPartitionPrice

import Mathlib.Tactic

open ThresholdJam

example : bill (fun k => k) 1 4 = 5 := by decide
example : Partition 4 (fun _ => 1) (fun _ => 2) 3 2 :=
  .piece 3 (by decide) (by decide) .nil
example (n m b : ℕ) (w : ℕ → ℕ) :
    (∃ s, s 0 = 0 ∧ Monotone s ∧ s n = m ∧ safe n b w (fun _ => 1) s) ↔
      m ≤ rounds [(n, w)] b := (adaptive [] n b m w).2
