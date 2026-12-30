/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Control
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale

variable (s : Scale)

-- Initially the kept counts vanish and the common open counts are at most n.
example : s.Good 0 (Board.start (Fin s.n)) := by
  have h (D : Finset (Fin s.n)) : (D.card : ℝ) ≤ s.n := by
    exact_mod_cast (Finset.card_le_univ D).trans_eq (Fintype.card_fin _)
  constructor
  · intro x
    rw [q, pow_zero, mul_one]
    exact (h _).trans (by linarith [s.n_pos])
  · intro x
    simp [Board.start, nbr]
  · intro x y _
    simp [Board.common, Board.start, nbr]
  · intro x y _
    rw [q, pow_zero, one_pow, mul_one]
    exact (h _).trans (by linarith [s.n_pos])
  · intro x y _
    simp [Board.mixed, Board.start, nbr, q]

example (i : ℕ) (A : Board (Fin s.n)) (X Y : Finset (Fin s.n))
    (h : ¬ Active (nbr A.kept) (s.m ^ 30) X Y) :
    s.cutCost i (crossing X Y) X Y A = 0 := by
  simp [cutCost, h]

end MathlibExt.Combinatorics.TriangleRamseyMinimal.Scale
