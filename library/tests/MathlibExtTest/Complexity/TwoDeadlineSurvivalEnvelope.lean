/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoDeadlineSurvivalEnvelope
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (v : ℝ) :
    (∃ p : Fin 3 → ℝ, ((∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧ (∑ i,p i*(1/2:ℝ)^i.val)=3/4) ∧
      (∑ i,p i*((1/2:ℝ)^2)^i.val)=v) ↔ v∈Set.Icc (5/8:ℝ) (11/16) := by
  have z := (two_deadline_survival_envelope 2 0 (by decide) (1/2) (3/4)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).1 v
  norm_num at z ⊢; exact z
