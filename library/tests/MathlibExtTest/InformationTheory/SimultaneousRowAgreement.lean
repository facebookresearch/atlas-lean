/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SimultaneousRowAgreement
import Mathlib.Tactic.NormNum

open InformationTheory.SimultaneousRowAgreement Finset

-- The same four-row, degree-six ternary table works at two different sizes and cutoffs:
-- no row hits a singleton five times; no doubleton contains all entries of all four rows.
example : ∃ G : Fin 4 → Fin 6 → Fin 3,
    (∀ T : Finset (Fin 3), T.card = 1 → (rows G T 5).card < 1) ∧
    (∀ T : Finset (Fin 3), T.card = 2 → (rows G T 6).card < 4) := by
  obtain ⟨G, h⟩ := unified 4 6 3
  refine ⟨G, ?_, ?_⟩
  · intro T ht
    have hh := (h T (2 / 3) (by constructor <;> norm_num)).2 (card_pos.mp (by omega)) 1 (by decide)
    have hc : cutoff 6 (2 / 3) = 5 := by norm_num [cutoff]
    rw [ht, hc] at hh; apply hh
    have hn : (∑ j ∈ Icc 5 6, (6 : ℕ).choose j * 1 ^ j * (3 - 1) ^ (6 - j) : ℕ) = 13 := by decide
    rw [charge, tail, hn]; norm_num [Nat.choose]
  · intro T ht
    have hh := (h T 1 (by constructor <;> norm_num)).2 (card_pos.mp (by omega)) 4 (by decide)
    rw [ht, show cutoff 6 1 = 6 by simp [cutoff]] at hh; apply hh
    norm_num [charge, tail, Nat.choose]

-- Agreement exactly 1/2 is not enough for an interior threshold; full agreement does
-- qualify at α=1. Here rows 0 and 1 have respectively one and two hits on the singleton.
private def G (x d : Fin 2) : Fin 2 := if x = 1 ∨ d = 0 then 0 else 1
example : rows G {0} (cutoff 2 (1 / 2)) = {1} ∧ rows G {0} (cutoff 2 1) = {1} := by
  have h : cutoff 2 (1 / 2) = 2 := by norm_num [cutoff]
  rw [h, show cutoff 2 1 = 2 by simp [cutoff]]; decide
