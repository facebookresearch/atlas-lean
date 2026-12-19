/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.ToChunksUniform

/-! # Tests for uniform list chunks -/

namespace ToChunksUniformTests

private theorem pairChunks :
    ([1, 2, 3, 4] : List Nat).toChunks 2 = [[1, 2], [3, 4]] :=
  List.toChunks_flatMap_of_const_length (by decide) (fun n : Nat => [n, n + 1]) [1, 3]
    (fun _ _ => rfl)

example : ([3, 4] : List Nat).length = 2 :=
  List.length_eq_of_mem_toChunks_of_dvd (by decide) [1, 2, 3, 4] (by decide) _ (by
    rw [pairChunks]
    decide)

example : ¬ (∀ c ∈ ([1, 2, 3] : List Nat).toChunks 2, c.length = 2) := by
  intro h
  have hlen := List.length_flatMap_of_const_length (fun c => c) _ h
  rw [List.flatMap_id', List.flatten_toChunks, List.length_toChunks _ _ (by decide)] at hlen
  exact (by decide : (3 : Nat) ≠ 2 * ((3 + 2 - 1) / 2)) hlen

-- At size zero, two different partitions into empty blocks can have the same flattening.
example : ([[]] : List (List Nat)).flatten = [[], []].flatten ∧
    ([[]] : List (List Nat)) ≠ [[], []] := by decide

example : ([1, 2, 3, 4] : List Nat).toChunks 2 = [[1, 2], [3, 4]] := by
  apply List.eq_of_flatten_eq_of_length_eq (by decide : 0 < 2)
  · exact List.length_eq_of_mem_toChunks_of_dvd (by decide) _ (by decide)
  · intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> decide
  · rw [List.flatten_toChunks]
    decide

-- The length hypothesis only needs to hold on the given list.
example : ([true, true].flatMap fun b => if b then [1, 2] else [3]).length = 2 * 2 :=
  List.length_flatMap_of_const_length _ _ (by
    intro b hb
    have ht : b = true := by simpa using hb
    subst b
    rfl)

end ToChunksUniformTests
