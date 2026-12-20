/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tiling.IntegerPeriodicity
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

private lemma even_count (n : ℤ) :
    ({z : ℤ | z % 2 = 0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ)) n +
      ({z : ℤ | z % 2 = 0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ)) (n - 1) = 1 := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split <;> split <;> omega

-- The two distinct offsets 0 and 1 cover each integer exactly once.
private theorem even_offsets_cover_once : ∃ p : ℤ, 0 < p ∧
    Function.Periodic (({z : ℤ | z % 2 = 0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ))) p := by
  apply Set.exists_pos_periodic_indicator_of_sum_sub_eq
    (f := fun i : Fin 2 ↦ (i.val : ℤ)) (t := 1)
  intro n
  simpa [Fin.sum_univ_two] using even_count n

-- The multiset [0, 1, 0, 1] has the same support, with each offset occurring twice.
private theorem repeated_offsets_cover_twice : ∃ p : ℤ, 0 < p ∧
    Function.Periodic (({z : ℤ | z % 2 = 0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ))) p := by
  apply Set.exists_pos_periodic_indicator_of_multiset_sum_sub_eq
    (A := ([0, 1, 0, 1] : List ℤ)) (by simp [Multiset.coe_eq_zero]) (t := 2)
  intro n
  simpa [Multiset.map_coe, Multiset.sum_coe, List.sum_cons, Nat.add_assoc] using
    congrArg (fun k : ℕ ↦ k + k) (even_count n)

-- Equal offsets give a window of width zero. The covering level may also be zero.
private theorem zero_width_and_zero_multiplicity : ∃ p : ℤ, 0 < p ∧
    Function.Periodic ((∅ : Set ℤ).indicator (fun _ ↦ (1 : ℕ))) p := by
  apply Set.exists_pos_periodic_indicator_of_multiset_sum_sub_eq
    (A := ([0, 0] : List ℤ)) (by simp [Multiset.coe_eq_zero]) (t := 0)
  intro n
  simp [Multiset.map_coe, Multiset.sum_coe]

-- With a singleton translation set the coverage differs at 0 and 2.
private theorem singleton_has_nonconstant_coverage : ¬∃ t : ℕ, ∀ n : ℤ,
    ((([0, 1] : List ℤ) : Multiset ℤ).map
      (fun a ↦ ({0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ)) (n - a))).sum = t := by
  rintro ⟨t, ht⟩
  have eq := (ht 0).trans (ht 2).symm
  simp [Multiset.map_coe, Multiset.sum_coe, Set.indicator_apply] at eq

private theorem singleton_has_no_positive_period : ¬∃ p : ℤ, 0 < p ∧
    Function.Periodic (({0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ))) p := by
  rintro ⟨p, hp, hper⟩
  simpa [Set.indicator_apply, ne_of_gt hp] using hper 0

-- Dropping nonemptiness would let the preceding nonperiodic set satisfy the zero count.
private theorem empty_offsets_have_zero_coverage (n : ℤ) :
    ((0 : Multiset ℤ).map (fun a ↦ ({0} : Set ℤ).indicator (fun _ ↦ (1 : ℕ)) (n - a))).sum = 0 := by
  simp
