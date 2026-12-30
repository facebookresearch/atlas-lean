/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.TailRigidity
import Mathlib.Tactic.FinCases

/-! # Transferring a bound to a column with two zeros -/

open MathlibExt.NumberTheory.TernaryShear

example {A : Mat} {ε : ℝ} (hu : IsUnit A.det) (ha : Transverse A) (he : 0 < ε)
    (hg : RestrictedGap ε A) : ε ≤ |value (form A) ![0, 0, 1]| := by
  have heq : embed ![0, 0, 1] = ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp [embed]
  rw [← heq]
  exact unrestricted hu ha he hg _ (by decide)
