/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OneDescentPermutations

/-!
# Tests for permutations with at most one descent

Values are numbered from `0`, so the pattern `231` is `1 2 0` and `312` is `2 0 1`.
-/

open MetaMathlibExt MetaMathlibExt.MinimalDescentPermutations
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

namespace OneDescentPermutationsTest

-- `321`, `3142` and `2143` have two descents.
example : permDescents perm321 = 2 ∧ permDescents perm3142 = 2 ∧ permDescents perm2143 = 2 :=
  ⟨permDescents_perm321, permDescents_perm3142, permDescents_perm2143⟩

-- The split of `Fin 4` that puts `1` and `3` first is `1 3 0 2`.
example : List.ofFn (splitPerm 4 fun x => x = 1 || x = 3) = [1, 3, 0, 2] := by
  rw [ofFn_splitPerm]
  decide

-- `1 3 0 2` has one descent, so it is a split.
def perm1302 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

example : ∃ keep : Fin 4 → Bool, List.ofFn perm1302 = splitList 4 keep :=
  exists_keep_of_permDescents_le_one (by decide)

-- `3 0 2 1` has two descents and contains `321`.
def perm3021 : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

example : HasPattern perm3021 perm321 ∨ HasPattern perm3021 perm3142 ∨
    HasPattern perm3021 perm2143 :=
  hasPattern_of_two_le_permDescents (by decide)

example : HasPattern perm3021 perm321 := by decide

-- For `K = 2` and `K = 3`, enumeration agrees with the count `2 ^ (K - 1)`.
example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 3) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 2) ≠ Fin.last 2).card = 2 := by
  decide

example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 3) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 2) ≠ Fin.last 2).card = 2 ^ (2 - 1) :=
  card_oneDescent_ends_moved (by norm_num)

example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 4) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 3) ≠ Fin.last 3).card = 4 := by
  decide

-- The source's Example 10: for `K = 4` there are `8` such permutations of `Fin 5`.
example : (Finset.univ.filter fun δ : Equiv.Perm (Fin 5) =>
    permDescents δ = 1 ∧ δ 0 ≠ 0 ∧ δ (Fin.last 4) ≠ Fin.last 4).card = 8 :=
  card_oneDescent_ends_moved (K := 4) (by norm_num)

-- For `K = 2` the patterns `321`, `3142`, `2143`, `231`, `312` are no antichain: `3142` contains
-- `231` (at positions `0, 2, 3`) and `312` (at positions `0, 1, 3`).
def perm120 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def perm201 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

example : HasPattern perm3142 perm120 ∧ HasPattern perm3142 perm201 := by decide

end OneDescentPermutationsTest
