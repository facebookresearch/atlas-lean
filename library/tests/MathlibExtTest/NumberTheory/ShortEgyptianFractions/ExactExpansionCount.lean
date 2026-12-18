/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ShortEgyptianFractions.ExactExpansionCount

open scoped BigOperators

-- The empty reciprocal sum is zero, so there are no length-zero expansions.
example :
    let E : Set (Fin 0 → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    E = ∅ ∧ E.Finite ∧ E.ncard = 0 := by
  intro E
  have h : E = ∅ := by ext d; simp [E]
  exact ⟨h, by simp [h], by simp [h]⟩

-- With no coordinates the box has one tuple, and the bound is 0^0 = 1.
example :
    Fintype.card (∀ i : Fin 0, ↥(Finset.Icc 1 (0 ^ (2 ^ i.val)))) = 1 ∧
      (0 : ℕ) ^ (2 ^ (0 : ℕ) - 1) = 1 := by
  simp

-- In length one the reciprocal equation forces the unique denominator to be one.
example :
    let E : Set (Fin 1 → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    E.Finite ∧ E.ncard = 1 := by
  intro E
  have h : E = {fun _ ↦ 1} := by
    ext d
    constructor
    · intro hd
      have hsum : (1 : ℚ) / (d 0 : ℚ) = 1 := by simpa using hd.2.2
      have hq : (d 0 : ℚ) = 1 := by simpa [one_div] using hsum
      have hd₀ : d 0 = 1 := by exact_mod_cast hq
      exact Set.mem_singleton_iff.mpr (funext fun i ↦ Fin.eq_zero i ▸ hd₀)
    · intro hd
      obtain rfl := Set.mem_singleton_iff.mp hd
      exact ⟨by decide, by decide, by norm_num⟩
  simp [h]

-- There are 2 choices for the first coordinate of the length-two box and 4 for the second.
example :
    Fintype.card (∀ i : Fin 2, ↥(Finset.Icc 1 (2 ^ (2 ^ i.val)))) = 8 := by
  norm_num [Fintype.card_pi, Fintype.card_coe, Fin.prod_univ_two]

-- The exact length-three expansion (2, 3, 6) qualifies; permuting it preserves the sum but not
-- strict increase, and increasing the final denominator to 7 preserves order but not the sum.
example :
    let E : Set (Fin 3 → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    ![2, 3, 6] ∈ E ∧ ![3, 2, 6] ∉ E ∧ ![2, 3, 7] ∉ E := by
  intro E
  refine ⟨⟨by decide, by decide, by norm_num [Fin.sum_univ_succ]⟩, ?_, ?_⟩
  · intro h
    exact (by decide : ¬ StrictMono (![3, 2, 6] : Fin 3 → ℕ)) h.2.1
  · intro h
    have hsum := h.2.2
    norm_num [Fin.sum_univ_succ] at hsum

-- Lean's totalized division makes the two reciprocals below sum to one, but a zero denominator
-- still disqualifies the tuple.
example :
    let d : Fin 2 → ℕ := ![0, 1]
    let E : Set (Fin 2 → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1 ∧ d ∉ E := by
  intro d E
  refine ⟨by decide, by norm_num [d, Fin.sum_univ_succ], ?_⟩
  intro h
  have hpos := h.1 (0 : Fin 2)
  norm_num [d] at hpos

-- Use both conclusions of the public theorem in a nonempty case.
example :
    let E : Set (Fin 3 → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    E.Finite ∧ E.ncard ≤ 2187 :=
  EgyptianFraction.one_expansions_finite_and_bounded 3
