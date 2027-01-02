/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UncertainGainMinimaxTransition
import Mathlib.Tactic

open Set InformationTheory

-- For gains from one through three and noise variance 1/4, the least possible
-- worst-case risk is 5/16, achieved only at coefficient 1/2.
example (a : ℝ) : let R := fun a g : ℝ => (1/4)*a^2+(a*g-1)^2
    5/16≤max (R a 1) (R a 3) ∧ (5/16=max (R a 1) (R a 3) ↔ a=1/2) := by
  intro R
  have h := uncertain_gain_minimax_transition 1 3 1 (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have v := h.2.1 a
  have opt := h.2.2.2.1 (by norm_num)
  rw [opt] at v
  convert v using 1 <;> norm_num [R]
