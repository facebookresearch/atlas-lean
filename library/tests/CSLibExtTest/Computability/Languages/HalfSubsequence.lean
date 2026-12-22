/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.HalfSubsequencePadded

/-! # Tests for exact half-length subsequences -/

open Cslib.Language

-- The empty output is possible exactly when the empty source word is present.
example {α : Type*} (L : Language α) : [] ∈ halfSubseq L ↔ [] ∈ L := by
  constructor
  · rintro ⟨y, hy, _, hlen⟩
    have heq : y = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simpa [heq] using hy
  · intro h
    exact ⟨[], h, .slnil, rfl⟩

-- Nonconsecutive retained positions are allowed.
example : [false, false] ∈ halfSubseq ({[false, true, false, true]} : Language Bool) :=
  ⟨_, rfl, by decide, rfl⟩

-- A permutation of the retained letters need not occur in the required order.
example : [true, false] ∉ halfSubseq ({[false, false, true, true]} : Language Bool) := by
  rintro ⟨y, hy, hs, _⟩
  change y = _ at hy
  subst y
  revert hs
  decide

-- Deleting symbols from an odd-length word cannot give an exact half.
example (w : List Bool) : w ∉ halfSubseq ({[true, false, true]} : Language Bool) := by
  rintro ⟨y, hy, _, hlen⟩
  change y = _ at hy
  subst y
  change 3 = 2 * w.length at hlen
  omega

example : ([0, 1] : List (Fin 3)) ∈ halfSubseq paddedBlockLanguage :=
  (mem_halfSubseq_paddedBlock_runs 1 1).2 le_rfl

example : ([0, 0, 1] : List (Fin 3)) ∉ halfSubseq paddedBlockLanguage :=
  fun h => (by decide : ¬ 2 ≤ 1) ((mem_halfSubseq_paddedBlock_runs 2 1).1 h)

example : (halfSubseq paddedBlockLanguage).IsContextFree ∧
    ¬ (halfSubseq paddedBlockLanguage).IsRegular :=
  ⟨IsRegular.isContextFree_halfSubseq paddedBlock_halfSubseq_regularity.1,
    paddedBlock_halfSubseq_regularity.2.2⟩

#print axioms Cslib.Language.IsRegular.isContextFree_halfSubseq
#print axioms Cslib.Language.mem_halfSubseq_paddedBlock_runs
#print axioms Cslib.Language.paddedBlock_halfSubseq_regularity
