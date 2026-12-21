/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DoublingGradeExposureFloor
import Mathlib.Tactic

-- Extend integer ticket words and keep a separate count of those whose highest
-- grade equals today's target. A geometric-tail catalogue clears three audits
-- and then misses the next; passing a short prefix does not force optimality.
private def words (below same : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let (lower,hit) := words below same n
           (below*lower,(below+same)*hit+same*lower)
private def passes (below same n : ℕ) := decide (32^n ≤ 4*(words below same n).2)

example : passes 16 8 2 ∧ passes 24 4 4 ∧ passes 28 2 8 ∧ ¬passes 30 1 16 := by decide
