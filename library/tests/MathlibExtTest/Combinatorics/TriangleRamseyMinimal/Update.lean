/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Update
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

private noncomputable def first : Board (Fin 3) :=
  (Board.start (Fin 3)).play (some (.inl s(0, 1)))

example : first.Legal :=
  Board.legal_accept _ Board.start_legal (by simp [Board.start])

example : s(0, 2) ∉ (first.play (some (.inl s(1, 2)))).free := by
  simp [Board.play, Board.removed, Board.mem_closes, first]

example : s(0, 2) ∈ (first.play (some (.inr s(1, 2)))).free := by
  simp [Board.play, Board.removed, Board.mem_closes, first, Board.start]

example : ∃ w, (Board.start (Fin 3)).Balanced (1 / 8) (1 / 4) w := by
  refine Board.balance _ (by norm_num) ?_ ?_
  · intro e he
    have hc : (Board.start (Fin 3)).closes e = {e} := by
      induction e using Sym2.ind with | _ x y =>
      simp [Board.closes_mk, Board.start, nbr]
    rw [Board.discard, hc]
    norm_num [he]
  · have hc : (Board.start (Fin 3)).free.card = 3 := by decide
    norm_num [hc]

end MathlibExt.Combinatorics.TriangleRamseyMinimal
