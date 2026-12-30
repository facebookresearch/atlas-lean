/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.YangChen

open MetaMathlibExt

-- Both extremal choices partially fill the middle coordinate.
example (a : Fin 3 → ℤ) (ha : StrictMono a) :
    5 ≤ (generalizedHFoldSumset a ![2, 3, 2] 3).card := by
  have lower := (yangChen_card_generalizedHFoldSumset_ge ![2, 3, 2] (by decide) 3
    (by decide) (by decide)).1 a ha
  have hbound : yangChenBound ![2, 3, 2] 3 = 5 := by
    rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![2, 3, 2] (by decide) 3
      (by decide) (by decide)).2, generalizedHFoldSumset_eq_image_coefficients]
    decide
  rw [hbound] at lower
  exact_mod_cast lower

-- A translated interval attains the five-element bound.
example : generalizedHFoldSumset ![(-1 : ℤ), 0, 1] ![2, 3, 2] 3 = Finset.Icc (-2) 2 := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- At full capacity both greedy choices use every copy, including repeated terms.
example : yangChenBound ![2, 1] 3 = 1 ∧
    generalizedHFoldSumset ![(-3 : ℤ), 4] ![2, 1] 3 = {-2} := by
  rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![2, 1] (by decide) 3
    (by decide) (by decide)).2]
  constructor <;> rw [generalizedHFoldSumset_eq_image_coefficients] <;> decide

-- With one copy of the middle term the pair sums and the doubled last term are distinct.
example : generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 1, 2] 2 = {0, 3, 5, 8} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- Two copies of the middle term give an extra sum when the gaps differ.
private theorem unequal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2 = {0, 2, 3, 5} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- With equal gaps the doubled middle term collides with the sum of the endpoints.
private theorem equal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 3] ![1, 2, 1] 2 = {0, 2, 4} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

private theorem double_middle_bound : yangChenBound ![1, 2, 1] 2 = 3 := by
  rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![1, 2, 1] (by decide) 2
    (by decide) (by decide)).2, generalizedHFoldSumset_eq_image_coefficients]
  decide

example : yangChenBound ![1, 2, 1] 2 <
    (generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2).card := by
  rw [double_middle_bound, unequal_double_sums]
  decide

private theorem strictMono_unequal : StrictMono (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem strictMono_equal : StrictMono (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 :=
  (Set.IsAPOfLength.range_fin_three_iff strictMono_equal).2 (by decide)

example : ¬ (Set.range (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  rw [Set.IsAPOfLength.range_fin_three_iff strictMono_unequal]
  decide

-- The one-copy clause gives the same cardinality as the independent enumeration.
example : ((generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 1, 2] 2).card : ℤ) = 4 := by
  exact ((yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_unequal ![1, 1, 2]
    (by decide) 2 (by decide) (by decide)).1 rfl).trans yangChenBound_one_one_two_two

-- The two-copy clause recognizes the progression from the independently enumerated sumset.
example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  apply ((yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_equal ![1, 2, 1]
    (by decide) 2 (by decide) (by decide)).2 (by decide)).mp
  rw [double_middle_bound, equal_double_sums]
  decide

-- Two disjoint stretches of length two, with one further summand to be filled.
example (a : Fin 6 → ℤ) (ha : StrictMono a)
    (hc : ((generalizedHFoldSumset a (fun _ => 1) 3).card : ℤ) =
      yangChenBound (fun _ : Fin 6 => 1) 3) : a 2 - a 0 = a 5 - a 3 := by
  exact YangChen.sub_eq_sub_of_card_eq ha (by decide) (by decide) (by decide) hc
    (by decide) (by decide) (by decide) (by decide) rfl

-- The two representations of index sum three must agree at equality.
example (a : Fin 4 → ℤ) (ha : StrictMono a)
    (hc : ((generalizedHFoldSumset a (fun _ => 1) 2).card : ℤ) =
      yangChenBound (fun _ : Fin 4 => 1) 2) :
    ∑ i, a i * (![1, 0, 0, 1] i : ℕ) = ∑ i, a i * (![0, 1, 1, 0] i : ℕ) := by
  exact (YangChen.card_eq_iff_weight_eq ha (r := fun _ => 1) (by decide) (h := 2)
    (by decide) (by decide)).mp hc ![1, 0, 0, 1] ![0, 1, 1, 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Two copies of the shared endpoint also allow the comparison of adjacent gaps.
example (a : Fin 4 → ℤ) (ha : StrictMono a)
    (hc : ((generalizedHFoldSumset a ![1, 1, 2, 1] 3).card : ℤ) =
      yangChenBound ![1, 1, 2, 1] 3) : a 2 - a 1 = a 3 - a 2 := by
  exact YangChen.gap_eq_of_card_eq ha (r := ![1, 1, 2, 1]) (by decide) (h := 3)
    (by decide) (by decide) hc rfl rfl le_rfl (fun _ => by decide)

private theorem ones_five_bound : yangChenBound (fun _ : Fin 5 => 1) 2 = 7 := by
  rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices (fun _ : Fin 5 => 1)
    (by decide) 2 (by decide) (by decide)).2, generalizedHFoldSumset_eq_image_coefficients]
  decide

private theorem strictMono_odd : StrictMono (![(1 : ℤ), 3, 5, 7, 9] : Fin 5 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem strictMono_skip : StrictMono (![(0 : ℤ), 1, 2, 3, 5] : Fin 5 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

-- Five odd numbers have only seven sums of two distinct terms, so they form a progression.
example : (Set.range (![(1 : ℤ), 3, 5, 7, 9] : Fin 5 → ℤ)).IsAPOfLength 5 := by
  apply (yangChen_card_generalizedHFoldSumset_eq_iff_isAP (by decide) (fun _ => 1) (by decide) 2
    (by decide) (by decide) _ strictMono_odd).mp
  rw [ones_five_bound, generalizedHFoldSumset_eq_image_coefficients]
  decide

-- Skipping the value four gives an eighth sum, so these five terms are not a progression.
example : ¬ (Set.range (![(0 : ℤ), 1, 2, 3, 5] : Fin 5 → ℤ)).IsAPOfLength 5 := by
  intro hap
  have hcard := (yangChen_card_generalizedHFoldSumset_eq_iff_isAP (by decide) (fun _ => 1)
    (by decide) 2 (by decide) (by decide) _ strictMono_skip).mpr hap
  rw [ones_five_bound, generalizedHFoldSumset_eq_image_coefficients] at hcard
  revert hcard
  decide
