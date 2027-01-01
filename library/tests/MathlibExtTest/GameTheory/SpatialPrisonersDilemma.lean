/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SpatialPrisonersDilemma
import Mathlib.Tactic

/-! # Tests for imitating the best neighbor in the Prisoner's Dilemma on a line

* $b = 7/4$: the cooperators $0, 1$ become $-1, \dots, 2$, and a single defector at $0$ alternates
  with period $2$, so it is back after two steps.
* $b = 5/2$: three cooperators $0, 1, 2$ stay as they are.
* $b = 4$: five cooperators $0, \dots, 4$ leave only defectors after three steps and not before.

Every hypothesis of the theorems is proved for these examples. -/

namespace MathlibExtTest.GameTheory.SpatialPrisonersDilemma

open MathlibExt.GameTheory.SpatialPrisonersDilemma

/-- For $b = 7/4$ the cooperators $0, 1$ become $-1, \dots, 2$. -/
example : next (7 / 4) (cBlock 0 1) = cBlock (-1) 2 :=
  next_cBlock_grow (by norm_num) (by norm_num)

/-- For $b = 7/4$ a single defector at $0$ is back after two steps. -/
example : (next (7 / 4))^[2] (dBlock 0 0) = dBlock 0 0 := by
  have h := next_dBlock_alternate (l := 0) (by norm_num : (3 / 2 : ℝ) < 7 / 4) (by norm_num)
  rw [Function.iterate_succ_apply', Function.iterate_one, h.1]
  simpa using h.2

/-- For $b = 5/2$ the cooperators $0, 1, 2$ stay as they are. -/
example : next (5 / 2) (cBlock 0 2) = cBlock 0 2 :=
  next_cBlock_frozen (by norm_num) (by norm_num) (by norm_num)

/-- For $b = 4$ the cooperators $0, \dots, 4$ leave only defectors after three steps, and not
before. -/
example : (next 4)^[3] (cBlock 0 4) = (fun _ => false) ∧
    ∀ j < 3, (next 4)^[j] (cBlock 0 4) ≠ fun _ => false := by
  have h := next_iterate_cBlock (b := 4) (l := 0) (by norm_num) 5 (by norm_num)
  norm_num at h
  exact h

end MathlibExtTest.GameTheory.SpatialPrisonersDilemma
