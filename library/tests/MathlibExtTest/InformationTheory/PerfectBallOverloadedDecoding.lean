/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PerfectBallOverloadedDecoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset InformationTheory

-- Three codewords on a four-cycle; one outside word is covered, giving score 7/4.
example : let C := ({0, 1, 2} : Finset (Fin 4))
    let edge := fun x y : Fin 4 => decide (x = y + 1 ∨ y = x + 1)
    IsGreatest {s : ℝ | ∃ g : Fin 4 → Fin 4, (∀ y, g y ∈ C) ∧
      (∑ y, if g y = y then (1/2:ℝ) else if edge (g y) y then 1/4 else 0) = s} (7/4) := by
  intro C edge
  have h := (perfect_ball_overloaded_decoding C (by decide) edge (1/2) (1/4)
    (by norm_num) (by norm_num))
  have cc : C.card = 3 := by decide
  have cov : ∀ y ∉ C, ∃ x ∈ C, edge x y = true := by decide
  have e := h.2.2.mpr cov; have opt := h.1
  rw [e] at opt; have nc : Cᶜ.card = 1 := by decide
  rw [cc,nc] at opt; convert opt using 1; norm_num
