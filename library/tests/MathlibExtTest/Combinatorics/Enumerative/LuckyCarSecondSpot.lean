/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.LuckyCarSecondSpot

/-! # Tests for the number of parking functions in which the second spot is lucky -/

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

-- Of the three parking functions of length two, (0, 1) and (1, 0) put a car that prefers spot 1
-- there; in (0, 0) the second car takes spot 1 after preferring spot 0.
example : (∑ i : Fin 2, (q 2 i ⟨1, by norm_num⟩ : ℚ)) = 2 := by
  rw [sum_q_second_spot 2 le_rfl]
  norm_num

-- For three cars the formula gives 3/4 · 16 - 1/4 · 4 = 11 of the 16 parking functions.
example : (∑ i : Fin 3, (q 3 i ⟨1, by norm_num⟩ : ℚ)) = 11 := by
  rw [sum_q_second_spot 3 (by norm_num)]
  norm_num

-- Independently enumerate those 11 parking functions of length three.
example : (Finset.univ.filter (fun f : Fin 3 → Fin 3 =>
    IsParkingFunction 3 f ∧ ∃ i, f i = 1 ∧ parkSpots f i = 1)).card = 11 := by decide

-- For four cars the formula gives 3/4 · 125 - 1/4 · 27 = 87.
example : (∑ i : Fin 4, (q 4 i ⟨1, by norm_num⟩ : ℚ)) = 87 := by
  rw [sum_q_second_spot 4 (by norm_num)]
  norm_num
