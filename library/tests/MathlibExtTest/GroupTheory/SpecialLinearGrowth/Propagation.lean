/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Propagation

/-!
# Coincident indices and the wall exponent
-/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E G : Type*} [Field E] [Group G] {n : ℕ}
    (φ : G →* GL (Fin n) E) (S : GL (Fin n) E) (B : Finset G) (i : Fin n) :
    onWall φ S B i i = ∅ := by
  classical
  simp [onWall]

example (n : ℕ) : wallPower n + 1 = (n + 1) * (n + 2) := by
  unfold wallPower
  ring
