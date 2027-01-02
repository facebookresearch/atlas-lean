/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Incidence

/-!
# A single conjugator
-/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups Pointwise

example {E G : Type*} [Field E] [Group G] [DecidableEq G] {n : ℕ}
    (φ : G →* GL (Fin n) E) (S : GL (Fin n) E) (x : G) (reg : Regular S (φ x)) :
    1 ≤ (diagonals φ S ({1} : Finset G)).card := by
  simpa using conjugate_bound φ (A := {1}) (by simp) reg
