/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.WreathProductConjugacySeparableKourovka2Problem17

open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.WreathProductConjugacySeparableKourovka2Problem17Wanted

-- The refutation itself.
example : ¬ wreathConjugacySeparableIff := wreathConjugacySeparableIff_refuted

-- Unfolded: some pair of conjugacy separable groups violates the proposed characterization.
example : ∃ (A B : Type) (_ : Group A) (_ : Group B), IsConjugacySeparable A ∧
    IsConjugacySeparable B ∧
    ¬ (IsConjugacySeparable (restrictedWreath A B) ↔
      ((∀ x y : A, x * y = y * x) ∨ Finite B)) := by
  by_contra h
  exact wreathConjugacySeparableIff_refuted fun A B _ _ hA hB =>
    by_contra fun hn => h ⟨A, B, _, _, hA, hB, hn⟩

-- Consequently the characterization cannot be applied as a criterion: no rule deciding conjugacy
-- separability of wreath products of conjugacy separable groups agrees with it everywhere.
example (P : ∀ (A B : Type) [Group A] [Group B], Prop)
    (hP : ∀ (A B : Type) [Group A] [Group B], IsConjugacySeparable A → IsConjugacySeparable B →
      (IsConjugacySeparable (restrictedWreath A B) ↔ P A B))
    (hP' : ∀ (A B : Type) [Group A] [Group B],
      P A B ↔ ((∀ x y : A, x * y = y * x) ∨ Finite B)) : False :=
  wreathConjugacySeparableIff_refuted fun A B _ _ hA hB => (hP A B hA hB).trans (hP' A B)
