/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ExpanderRightDegree

/-! # Splitting a right vertex of degree seven -/

open MathlibExt.Combinatorics.Coding.ExpanderRightDegree Finset

private def rows (_ : Fin 7) : Finset (Fin 3) := {0}

-- The original fibers have degrees 7, 0 and 0. The cap is 3 and the split has five vertices.
example : #{x | (0 : Fin 3) ∈ rows x} = 7 ∧ (7 * 1 : ℕ) ⌈/⌉ 3 = 3 ∧
    Fintype.card (Clones rows 3) = 5 := by decide

example : (∀ x, (splitRow rows 3 x).card = 1) ∧
    (∀ v, #{x | v ∈ splitRow rows 3 x} ≤ 3) ∧
    ∀ S : Finset (Fin 7), (S.biUnion rows).card ≤ (S.biUnion (splitRow rows 3)).card :=
  (regularize rows (c := 1) (fun _ ↦ card_singleton _)).2.2

-- At degree zero every old right vertex has precisely one isolated clone.
example : Fintype.card (Clones (fun _ : Fin 4 ↦ (∅ : Finset (Fin 2))) 0) = 2 := by decide
