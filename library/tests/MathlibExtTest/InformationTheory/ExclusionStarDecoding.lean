/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExclusionStarDecoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open InformationTheory Finset

-- Three colors and two children: nine winning pairs out of twelve feasible pairs.
example : let C := Fin 3
    IsGreatest (Set.range fun g : (Fin 2 → C) → C =>
        ∑ c, (univ.filter fun y : Fin 2 → C => (∀ i, y i ≠ c) ∧ g y = c).card) 9 := by
  intro C
  have h := (exclusion_star_decoding (C := Fin 3) 2).2.1
  have cnt : (univ.filter fun y : Fin 2 → Fin 3 => ¬ Function.Surjective y).card = 9 := by decide
  rw [cnt] at h; exact h
