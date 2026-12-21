/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.ThreeBlockProduct

/-!
# Tests for the three-block product language
-/

open Cslib.Language

example : [] ∈ threeBlockProduct := ⟨0, 0, rfl⟩

-- A zero first exponent admits every all-ones word.
example (n : ℕ) : List.replicate n true ∈ threeBlockProduct := ⟨0, n, by simp⟩

-- Without a middle one, even a split with a nonzero final exponent is admissible.
example (a c : ℕ) : List.replicate a false ++ List.replicate c false ∈ threeBlockProduct := by
  simpa using (mem_threeBlockProduct_iff (a := a) (b := 0) (c := c)).2 (Or.inl rfl)

-- With a middle one, the final exponent is forced: for factors 2 and 3, 6 works but 5 does not.
example : [false, false, true, true, true, false, false, false, false, false, false] ∈
    threeBlockProduct := ⟨2, 3, rfl⟩

example : [false, false, true, true, true, false, false, false, false, false] ∉
    threeBlockProduct := by
  intro h
  exact (by decide : ¬ (3 = 0 ∨ 5 = 2 * 3)) ((mem_threeBlockProduct_iff (a := 2)
    (b := 3) (c := 5)).mp h)

example : ¬ Language.IsContextFree threeBlockProduct := threeBlockProduct_not_isContextFree
example : ¬ Language.IsRegular threeBlockProduct := threeBlockProduct_not_isRegular
