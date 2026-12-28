/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticKnapsackMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# QUADRATIC KNAPSACK NP membership tests

The tests decide an instance whose best set of items takes both items and reaches the bound, the
same instance with a bound one higher, the same yes-instance with its capacity written in
noncanonical binary, two malformed instances and an undecodable bit string, and they extract the
verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticKnapsackMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

-- Two items of weight `1`, the capacity `2`, the profits `q₀₀ = 1`, `q₀₁ = 2`, `q₁₀ = 3` and
-- `q₁₁ = 1`, and the bound `K`.
private def twoItems (K : ℕ) : QuadraticKnapsackInstance := ([1, 1], 2, [[1, 2], [3, 1]], K)

-- Taking both items gives the profit `1 + 2 + 3 + 1 = 7`.
private theorem twoItems_accepted : quadraticKnapsackDec (bitEncode (twoItems 7)) = true := by
  classical
  simp only [quadraticKnapsackDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [twoItems, WellFormed], {0, 1}, by simp [twoItems], by simp [twoItems],
    by simp [twoItems]⟩

-- No set of items reaches the bound `8`: the profit of a set is at most the sum `7` of all the
-- entries.
private theorem twoItems_rejected : quadraticKnapsackDec (bitEncode (twoItems 8)) = false := by
  classical
  simp only [quadraticKnapsackDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, -, hP⟩
  have hsub : S ⊆ Finset.range 2 := fun k hk => Finset.mem_range.2 (hS k hk)
  let q : ℕ → ℕ → ℕ := fun k l => (([[1, 2], [3, 1]] : List (List ℕ)).getD k []).getD l 0
  have h : ∑ k ∈ S, ∑ l ∈ S, q k l ≤ 7 :=
    calc ∑ k ∈ S, ∑ l ∈ S, q k l ≤ ∑ k ∈ S, ∑ l ∈ Finset.range 2, q k l :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ k ∈ Finset.range 2, ∑ l ∈ Finset.range 2, q k l := Finset.sum_le_sum_of_subset hsub
      _ = 7 := by simp [q, Finset.sum_range_succ]
  exact absurd (hP.trans h) (by decide)

-- The capacity `2` written as the noncanonical payload `(false)`, which decodes to `2`.
private def noncanonical : List Bool :=
  delimit (bitEncode ([1, 1] : List ℕ)) ++ (delimit [false] ++
    (delimit (bitEncode ([[1, 2], [3, 1]] : List (List ℕ))) ++ bitEncode (7 : ℕ)))

private theorem noncanonical_accepted : quadraticKnapsackDec noncanonical = true := by
  have hd : bitDecode (α := QuadraticKnapsackInstance) noncanonical = some (twoItems 7) := rfl
  have h := twoItems_accepted
  simp only [quadraticKnapsackDec, bitDecode_bitEncode] at h ⊢
  rw [hd]
  exact h

-- Each of the next two instances is malformed: the first has capacity `0`, the second a profit
-- matrix with one row for two items.
example : quadraticKnapsackDec
    (bitEncode (([1, 1], 0, [[1, 2], [3, 1]], 0) : QuadraticKnapsackInstance)) = false := by
  classical
  simp [quadraticKnapsackDec, WellFormed]

example : quadraticKnapsackDec
    (bitEncode (([1, 1], 2, [[1, 2]], 0) : QuadraticKnapsackInstance)) = false := by
  classical
  simp [quadraticKnapsackDec, WellFormed]

example : quadraticKnapsackDec [true] = false := by
  have hd : bitDecode (α := QuadraticKnapsackInstance) [true] = none := rfl
  simp [quadraticKnapsackDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonical.length ∧ R (noncanonical, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoItems 8)).length →
      R (bitEncode (twoItems 8), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := quadraticKnapsack_mem_NP
  refine ⟨p, R, hR, (h _).mp noncanonical_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (twoItems 8), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoItems_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.QuadraticKnapsackMemNP
