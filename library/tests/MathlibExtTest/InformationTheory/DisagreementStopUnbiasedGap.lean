/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisagreementStopUnbiasedGap
import Mathlib.Tactic

open InformationTheory

-- Wait for two disagreements in iid comparisons with disagreement chance 1/2.
-- The expected raw fraction 2/(n+2) is strictly above 1/2.
example : (1/2:ℝ) < ∑' n : ℕ,
    ((n+1:ℝ)*(1/2:ℝ)^2*(1/2:ℝ)^n)*(2/(n+2:ℝ)) := by
  have h := (disagreement_stop_unbiased_gap 0 (1/2) (3/4) (by constructor <;> norm_num)).2.2.1
  norm_num [Nat.choose_one_right] at h ⊢; exact h
