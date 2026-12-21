/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RowSparseZeroCover
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (size : Fintype.card X * Fintype.card Y < 64)
    (row : ∀ x, (univ.filter fun y => f x y = true).card ≤ 2) :
    ∃ (A : Fin 6 → Fin 4 → Finset X) (B : Fin 6 → Fin 4 → Finset Y),
      ∀ x y, f x y = false ↔ ∃ i c, x ∈ A i c ∧ y ∈ B i c :=
  row_sparse_zero_cover f 2 6 (by decide) size row
