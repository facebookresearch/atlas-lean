/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.OneDeletionPermutationCliqueRigidity
public meta import MathlibExt.Combinatorics.Words.OneDeletionPermutationCliqueRigidity

import Mathlib.Tactic
open DeletionClique Finset

private def rot (t i j : Fin 3) := decide (i+t < j+t)
set_option synthInstance.maxSize 5000 in
example : (∀ a b : Fin 3, ∃ i, DeletionClique.erase i (rot a) (rot b)) ∧
    ¬∃ i, ∀ a b : Fin 3, DeletionClique.erase i (rot a) (rot b) := by
  unfold DeletionClique.erase; decide +kernel
