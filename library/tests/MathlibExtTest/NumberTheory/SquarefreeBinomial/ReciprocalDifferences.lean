/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.ReciprocalDifferences

open MathlibExt.NumberTheory.SquarefreeBinomial

example {h : ℝ} (hh : 0 ≤ h) :
    ReciprocalForm h 3 (2 * h) (fun x => 1 / x ^ 2 - 1 / (x + h) ^ 2) := by
  simpa using (ReciprocalForm.power (D := 0) le_rfl zero_le_one 2).difference hh (E := h)
    (by simp)
