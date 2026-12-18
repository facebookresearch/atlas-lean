/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono

/-!
# Tests of generalized Cohn labels

Uniqueness and index ordering on the two classical branches, inherited labels,
and mixed paths with a positive generalized parameter.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.23.
-/

namespace MathlibExtTest.NumberTheory
namespace GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono

open MetaMathlibExt

private theorem left_label : IsGenCohnLabel 0 1 (1, 2) !![7, 5; 11, 8] := by
  refine ⟨[false], Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · rw [fareyTree_false]
  · rw [genCohnTree_foldl]
    decide

private theorem right_label : IsGenCohnLabel 0 1 (2, 1) !![8, 5; 11, 7] := by
  refine ⟨[true], Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · norm_num [fareyTree, fareyTreeStep]
  · rw [genCohnTree_foldl]
    decide

example (q : ℕ × ℕ) (h : IsGenCohnLabel 0 1 q !![7, 5; 11, 8]) : q = (1, 2) :=
  (genCohnLabel_injective_index_strictMono 0 1).1 q (1, 2) _ h left_label

example (q : ℕ × ℕ) (h : IsGenCohnLabel 0 1 q !![8, 5; 11, 7]) : q = (2, 1) :=
  (genCohnLabel_injective_index_strictMono 0 1).1 q (2, 1) _ h right_label

example : (7 : ℚ) / 5 < 8 / 5 := by
  exact (genCohnLabel_injective_index_strictMono 0 1).2 (1, 2) (2, 1)
    !![7, 5; 11, 8] !![8, 5; 11, 7] left_label right_label (by norm_num)

example : (!![7, 5; 11, 8] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![8, 5; 11, 7] := by
  intro he
  have h := (genCohnLabel_injective_index_strictMono 0 1).1 (1, 2) (2, 1)
    !![7, 5; 11, 8] left_label (he ▸ right_label)
  norm_num at h

example (q : ℕ × ℕ)
    (h : IsGenCohnLabel 2 (-3) q (genCohnTree 2 (-3) [false, true]).2.1) : q = (2, 3) := by
  apply (genCohnLabel_injective_index_strictMono 2 (-3)).1 q (2, 3) _ h
  refine ⟨[false, true], Or.inr (Or.inl ⟨?_, rfl⟩)⟩
  norm_num [fareyTree, fareyTreeStep]

example :
    ((genCohnTree 2 (-3) [false, true]).2.1 0 0 : ℚ) /
        (genCohnTree 2 (-3) [false, true]).2.1 0 1 <
      ((genCohnTree 2 (-3) [true, false]).2.1 0 0 : ℚ) /
        (genCohnTree 2 (-3) [true, false]).2.1 0 1 := by
  apply (genCohnLabel_injective_index_strictMono 2 (-3)).2 (2, 3) (3, 2)
  · refine ⟨[false, true], Or.inr (Or.inl ⟨?_, rfl⟩)⟩
    norm_num [fareyTree, fareyTreeStep]
  · refine ⟨[true, false], Or.inr (Or.inl ⟨?_, rfl⟩)⟩
    norm_num [fareyTree, fareyTreeStep]
  · norm_num

example (q : ℕ × ℕ)
    (h : IsGenCohnLabel 1 2 q (genCohnTree 1 2 [false, true]).1) : q = (1, 2) := by
  apply (genCohnLabel_injective_index_strictMono 1 2).1 q (1, 2) _ h
  refine ⟨[false, true], Or.inl ⟨?_, rfl⟩⟩
  norm_num [fareyTree, fareyTreeStep]

example (q : ℕ × ℕ)
    (h : IsGenCohnLabel 1 2 q (genCohnTree 1 2 [true, false]).2.2) : q = (2, 1) := by
  apply (genCohnLabel_injective_index_strictMono 1 2).1 q (2, 1) _ h
  refine ⟨[true, false], Or.inr (Or.inr ⟨?_, rfl⟩)⟩
  norm_num [fareyTree, fareyTreeStep]

example :
    ((genCohnTree 1 2 [false, false]).1 0 0 : ℚ) /
        (genCohnTree 1 2 [false, false]).1 0 1 <
      ((genCohnTree 1 2 [true, true]).2.2 0 0 : ℚ) /
        (genCohnTree 1 2 [true, true]).2.2 0 1 := by
  apply (genCohnLabel_injective_index_strictMono 1 2).2 (0, 1) (1, 0)
  · refine ⟨[false, false], Or.inl ⟨?_, rfl⟩⟩
    norm_num [fareyTree, fareyTreeStep]
  · refine ⟨[true, true], Or.inr (Or.inr ⟨?_, rfl⟩)⟩
    norm_num [fareyTree, fareyTreeStep]
  · norm_num

end GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono
end MathlibExtTest.NumberTheory
