/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicGluingIndicesForEightRootDeletionsInE8

import Mathlib

open MetaMathlibExt

example : ∀ i : Fin 8,
    let w : Fin 8 → Fin 8 → ℤ :=
      ![![4, 7, 10, 5, 8, 6, 4, 2], ![7, 14, 20, 10, 16, 12, 8, 4],
        ![10, 20, 30, 15, 24, 18, 12, 6], ![5, 10, 15, 8, 12, 9, 6, 3],
        ![8, 16, 24, 12, 20, 15, 10, 5], ![6, 12, 18, 9, 15, 12, 8, 4],
        ![4, 8, 12, 6, 10, 8, 6, 3], ![2, 4, 6, 3, 5, 4, 3, 2]]
    w i i = (![4, 14, 30, 8, 20, 12, 6, 2] : Fin 8 → ℤ) i := by
  intro i
  exact (cyclic_gluing_indices_for_eight_root_deletions_in_e8.1 i).2.1
