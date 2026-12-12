/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PersistentErasureAmbiguity
import Mathlib.Tactic

open Real InformationTheory

-- At a balanced prior and erasure probabilities 1/4 versus 1/2, the normalized
-- two-transmission remainder is between zero and one quarter.
example : let A := (1 / 2 : ℝ) * (1 / 4)^2
    let B := (1 / 2 : ℝ) * (1 / 2)^2
    let H := -A * log (A / (A + B)) - B * log (B / (A + B))
    0 ≤ H / A - 2 * log 2 - 1 ∧ H / A - 2 * log 2 - 1 ≤ 1 / 4 := by
  intro A B H
  have h := (persistent_erasure_ambiguity (1 / 2) (1 / 4) (1 / 2)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)).1 2
  norm_num [A,B,H] at h ⊢
  exact h
