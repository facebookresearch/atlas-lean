/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyMidpoint
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt

-- For n = 3 the additional first-preference hypothesis matters: the midpoint can
-- prefer 1 instead of 3, and a later car can also be lucky.
example : stirlingLuckySet (n := 3) ![3, 3, 1, 2, 2, 1] = {1, 3, 4} := by decide +kernel

-- At the same odd order, with first preference 1, only cars 1 and 3 are lucky.
example : stirlingLuckySet (n := 3) ![1, 1, 3, 3, 2, 2] = {1, 3} := by decide +kernel

-- Invoke each clause through this ordinary import. Order two is the smallest possible
-- even midpoint case; order three exercises the conditional odd clause.
example : let w : Fin 4 → ℕ := ![1, 2, 2, 1]
    w 0 = 1 ∧ w 1 = 2 ∧ (stirlingLuckySet (n := 2) w).card = 2 := by
  dsimp only
  exact (stirling_second_lucky_eq_n 2 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 0 1 rfl rfl).1 (by decide)

example : let w : Fin 6 → ℕ := ![1, 1, 3, 3, 2, 2]
    w 2 = 3 ∧ (stirlingLuckySet (n := 3) w).card = 2 := by
  dsimp only
  exact (stirling_second_lucky_eq_n 3 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 0 2 rfl rfl).2 (by decide) rfl
