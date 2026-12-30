/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Pairs

namespace MathlibExt.GroupTheory.WordCompression

private def w : Word ℕ := [(0, true), (1, false), (0, true), (2, true), (1, false)]

example : edges (select (fun _ => true)) w = 2 := by decide

example : (packPairs List.length (fun _ => true) w).length = 3 := by decide

example : (packPairs List.length (fun _ => true) w).flatMap decodePair = w :=
  decode_pairs _ _ _

example : decodePair (w, false) = [] := by decide

example : decodePair ([(0, true), (1, false)], false) = [(1, true), (0, false)] := by decide

example : ∃ c : ℕ → Bool, 1 ≤ edges (select c) w := by
  obtain ⟨c, h⟩ := choosePairs [w] (by simp [w, List.isChain_cons_cons])
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_singleton,
    List.sum_singleton, List.length_singleton] at h
  rw [show w.length = 5 by decide] at h
  exact ⟨c, by omega⟩

end MathlibExt.GroupTheory.WordCompression
