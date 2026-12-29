/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.BoxEstimate
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary ArithmeticFunction

-- With both cutoffs equal to one the finite estimate uses only first coefficients.
example {f : ArithmeticFunction ℝ} (h : BoundedSums f 1) (hf : f 1 = 1) :
    ∀ s : ℝ, 0 ≤ s → s < 1 → 1 - s ≤ 1 + discrepancy s 1 + 7 := by
  intro s hs hu
  simpa [series, hf] using box_estimate (X := 1) (Y := 1) (B := 1) hs hu
    (by decide) (by decide) le_rfl h h h (by simp [mass, series, hf])
    (by simp [mass, series, hf]) (by simp [mass, series, hf])
    (by simp [mass, series]) (by simp [series, hf])
