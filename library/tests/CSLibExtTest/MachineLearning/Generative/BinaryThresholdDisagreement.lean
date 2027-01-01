/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.BinaryThresholdDisagreement
import Mathlib.Tactic.NormNum

/-! # Tests for disagreement at the binary classification threshold -/

open Cslib.MachineLearning.PACLearning

-- `3/4` and `1/4` get different labels, and `|3/4 - 1/2| = 1/4 ≤ 1/2 = |3/4 - 1/4|`.
example :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    binaryBayesClassifier id p ≠ binaryBayesClassifier id q ∧
      |(p : ℝ) - 1 / 2| ≤ |(p : ℝ) - q| := by
  intro p q
  refine ⟨?_, abs_sub_half_le_abs_sub_of_binaryBayesClassifier_ne ?_⟩ <;>
    norm_num [p, q, binaryBayesClassifier]

-- Ties go to label `0`: `q = 1/2` is labelled like `1/4`, not like `3/4`, and the bound is then an
-- equality, `|3/4 - 1/2| = |3/4 - 1/2|`.
example :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    binaryBayesClassifier id p ≠ binaryBayesClassifier id q ∧
      |(p : ℝ) - 1 / 2| = |(p : ℝ) - q| := by
  intro p q
  norm_num [p, q, binaryBayesClassifier]

-- The disagreement hypothesis is needed: `9/10` and `4/5` get the same label, and
-- `|9/10 - 1/2| = 2/5 > 1/10 = |9/10 - 4/5|`.
example :
    let p : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
    let q : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
    binaryBayesClassifier id p = binaryBayesClassifier id q ∧
      |(p : ℝ) - q| < |(p : ℝ) - 1 / 2| := by
  intro p q
  norm_num [p, q, binaryBayesClassifier, abs_of_pos]
