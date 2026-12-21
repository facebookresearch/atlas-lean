/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreePointsOutsideRhombus

/-!
# Tests for the rhombus counterexample

Recover an exterior nonfree point from the refutation and check both generator matrices.
-/

open MathlibExt.GroupTheory.FreePointsOutsideRhombusKourovka4Problem41Wanted

example : ∃ z : ℂ, 1 < |z.re| / 2 + |z.im| ∧ ¬ IsFreePoint z := by
  by_contra h
  apply pointsOutsideRhombusFree_refuted
  intro z hz
  by_contra hn
  exact h ⟨z, hz, hn⟩

example : upperMatrix.1 = !![1, 2; 0, 1] := rfl

example (z : ℂ) : (lowerMatrix z).1 = !![1, 0; z, 1] := rfl
