/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PermutationOneLineNotation

/-!
# Tests for one-line notations of permutations as lists
-/

open MetaMathlibExt

namespace PermutationOneLineNotationTest

-- `2 0 1` has two inversions, and `2 0 1 3` has five pairs of an entry and a smaller entry of
-- `1 0`.
example : listInv [2, 0, 1] = 2 := by decide

example : listCrossInv [2, 0, 1, 3] [1, 0] = 5 := by decide

-- The permutation `2 0 1` of `Fin 3`, from its one-line notation.
example : List.ofFn (permOfList [(2 : Fin 3), 0, 1] (by decide)) = [2, 0, 1] :=
  ofFn_permOfList _ _

example : permOfList [(2 : Fin 3), 0, 1] (by decide) 0 = 2 := by decide

-- `listInv` counts the inversions of a permutation.
def perm201 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

example : listInv ((List.ofFn perm201).map Fin.val) = 2 := by decide

example : permInversionCount perm201 = 2 := by
  rw [← listInv_map_val_ofFn]
  decide

-- `2 0 1` has one descent and its complement `0 2 1` has one, `3 - 1 = 2` together.
example : permDescents perm201 + permDescents (Fin.revPerm * perm201) = 2 :=
  permDescents_add_permDescents_revPerm_mul perm201

example : permDescents perm201 = 1 ∧ permDescents (Fin.revPerm * perm201) = 1 := by decide

end PermutationOneLineNotationTest
