/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NoisyScoreRange
import Mathlib.Tactic

open MathlibExt.GameTheory.NoisyScoreRange

example : ¬∃ F G : ℝ → ℝ, (∀ q ∈ Set.Icc (0 : ℝ) 1, F q ∈ Set.Icc 0 1 ∧ G q ∈ Set.Icc 0 1) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
      reward 0 (1 / 2) F G p p - reward 0 (1 / 2) F G p q=(p - q) ^ 2 := by
  simpa [one_mul] using (show ¬_ from mt (unit_range 0 (1 / 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 (by norm_num))
