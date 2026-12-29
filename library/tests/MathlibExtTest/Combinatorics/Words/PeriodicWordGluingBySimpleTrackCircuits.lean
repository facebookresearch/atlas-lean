/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PeriodicWordGluingBySimpleTrackCircuits
public meta import MathlibExt.Combinatorics.Words.PeriodicWordGluingBySimpleTrackCircuits

import Mathlib.Tactic
open PeriodicTracks

private def edges (i j : Fin 3) := j = i ∨ j = i+1 ∨ i = j+1
private def step (i j : Fin 3) (k : ℤ) := if j=i+1 then k else k+1

-- Every backtrack to its source advances; the three clockwise readings do not.
example : (∀ i j : Fin 3, ∀ k : ℤ, k < step j i (step i j k)) ∧ ¬ advances edges step := by
  constructor
  · intro i j k; fin_cases i <;> fin_cases j <;> simp [step]
  · intro h; have bad := h 0 [1,2] (by decide) (by dsimp [legal,edges]; decide) 0
    exact (by decide : ¬ (0 : ℤ) < 0) bad
