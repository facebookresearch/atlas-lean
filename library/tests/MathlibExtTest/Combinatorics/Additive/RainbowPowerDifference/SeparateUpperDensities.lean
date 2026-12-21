/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RainbowPowerDifference.SeparateUpperDensities
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Separating individual and simultaneous density witnesses -/

open Finset MetaMathlibExt.RainbowPowerDifferenceCounterexample

-- The ordinary public import refutes the original, separate-prefix proposition.
example : ¬ (∀ (k : ℕ) (_hk : 2 ≤ k)
    (c : ℕ → Fin 3)
    (_hdens : ∀ i : Fin 3, ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ((4 : ℝ) ^ (k / 2) - 1) / (3 * 4 ^ (k / 2)) + ε <
        (((Finset.Icc 1 N).filter fun x => c x = i).card : ℝ) / N),
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
      c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) :=
  not_exists_rainbow_powDiff_of_upperDensity

-- If every odd number is red, the two other colors cannot both occupy more than a
-- quarter of any one prefix. This includes the empty prefix under totalized division.
example (color : ℕ → Fin 3) (odd_red : ∀ x, x % 2 = 1 → color x = 0) (N : ℕ) : ∃ i : Fin 3,
    (((Icc 1 N).filter fun x => color x = i).card : ℝ) / N ≤ 1 / 4 := by
  classical
  let F (i : Fin 3) := (Icc 1 N).filter fun x => color x = i
  have dj : Disjoint (F 1) (F 2) := disjoint_left.mpr fun x h₁ h₂ => by
    have e := (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    exact (by decide : (1 : Fin 3) ≠ 2) e
  have even {x} (hx : x ∈ F 1 ∪ F 2) : x % 2 = 0 := by
    by_contra! no
    have red := odd_red x (by omega)
    rcases mem_union.mp hx with hx | hx <;> have := (mem_filter.mp hx).2 <;> omega
  have subset {x} (hx : x ∈ F 1 ∪ F 2) : x ∈ Icc 1 N := by
    rcases mem_union.mp hx with h | h <;> exact (mem_filter.mp h).1
  have bound := card_le_card_of_injOn (s := F 1 ∪ F 2) (t := Icc 1 (N / 2)) (· / 2) (by
    intro x hx; have := mem_Icc.mp (subset hx); have := even hx
    change x / 2 ∈ Icc 1 (N / 2)
    exact mem_Icc.mpr ⟨by omega, by omega⟩) (by
    intro x hx y hy eq; have := even hx; have := even hy; dsimp only at eq; omega)
  rw [card_union_of_disjoint dj, Nat.card_Icc] at bound
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · exact ⟨0, by norm_num⟩
  by_contra! h
  have bad (i) : (N : ℝ) / 4 < (F i).card := by
    have v := (lt_div_iff₀ (by exact_mod_cast pos : (0 : ℝ) < N)).mp (h i)
    change _ < ((F i).card : ℝ) at v; linarith
  have card : 2 * ((F 1).card + (F 2).card) ≤ N := by omega
  have realCard : (2 : ℝ) * ((F 1).card + (F 2).card) ≤ N := by exact_mod_cast card
  linarith [bad 1, bad 2]
