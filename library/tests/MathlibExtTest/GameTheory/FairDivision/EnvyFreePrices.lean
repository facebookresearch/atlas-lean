/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.EnvyFreePrices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tests for envy-free prices for a utilitarian assignment

One object shared by two players, with every assignment admissible: player `0` bids `3` for the
object and player `1` bids `1`, each bidding `0` for the empty bundle, and the cost is `C`. Giving
the object to player `0` is utilitarian.

* With `C = 1` the assignment satisfies the qualification condition, and the theorem gives
  envy-free contributions with `c 0 ≤ 3` and `c 1 ≤ 0`.
* With `C = 10` the theorem still gives envy-free contributions, but no contributions with
  `c i ≤ b i (B i)` sum to the cost: the qualification condition cannot be dropped.
-/

namespace MathlibExtTest.GameTheory.FairDivision.EnvyFreePrices

open Finset MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney

/-- The assignment giving the only object to player `0`. -/
def toZero : Assignment 2 (Fin 1) where
  bundle := ![Set.univ, ∅]
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  iUnion_bundle := Set.iUnion_eq_univ_iff.2 fun _ => ⟨0, by simp⟩

open Classical in
/-- One object, two players bidding `3` and `1` for it, cost `C`, every assignment admissible. -/
noncomputable def oneObject (C : ℝ) : Problem 2 (Fin 1) where
  one_le := by norm_num
  finite_objects := inferInstance
  admissible := Set.univ
  admissible_nonempty := ⟨toZero, trivial⟩
  perm_mem _ _ _ _ _ := trivial
  bid i S := if (0 : Fin 1) ∈ S then ![3, 1] i else 0
  cost := C

theorem toZero_isUtilitarian (C : ℝ) : (oneObject C).IsUtilitarian toZero := by
  refine ⟨trivial, fun B _ => ?_⟩
  have hcover : (0 : Fin 1) ∈ B.bundle 0 ∨ (0 : Fin 1) ∈ B.bundle 1 := by
    have h : (0 : Fin 1) ∈ ⋃ i, B.bundle i := B.iUnion_bundle ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hdisj : ¬ ((0 : Fin 1) ∈ B.bundle 0 ∧ (0 : Fin 1) ∈ B.bundle 1) := fun h =>
    Set.disjoint_left.1 (B.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)) h.1 h.2
  simp only [Fin.sum_univ_two, oneObject, toZero]
  rcases hcover with h | h
  · have h1 : (0 : Fin 1) ∉ B.bundle 1 := fun h' => hdisj ⟨h, h'⟩
    simp [h, h1]
  · have h0 : (0 : Fin 1) ∉ B.bundle 0 := fun h' => hdisj ⟨h', h⟩
    simp [h, h0]

theorem bid_toZero_zero (C : ℝ) : (oneObject C).bid 0 (toZero.bundle 0) = 3 := by
  simp [oneObject, toZero]

theorem bid_toZero_one (C : ℝ) : (oneObject C).bid 1 (toZero.bundle 1) = 0 := by
  simp [oneObject, toZero]

-- With cost `1`, the qualification condition holds, and the contributions can be chosen with
-- `c 0 ≤ 3` and `c 1 ≤ 0`.
example : ∃ c : (oneObject 1).Contributions, (oneObject 1).IsEnvyFree toZero c ∧
    c.amount 0 ≤ 3 ∧ c.amount 1 ≤ 0 := by
  have hq : (oneObject 1).SatisfiesQualification toZero := by
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [oneObject, toZero]
  obtain ⟨c, hc, hle⟩ := ((oneObject 1).exists_envyFree_of_isUtilitarian
    (toZero_isUtilitarian 1)).2 hq
  refine ⟨c, hc, ?_, ?_⟩
  · simpa [bid_toZero_zero] using hle 0
  · simpa [bid_toZero_one] using hle 1

-- With cost `10`, envy-free contributions exist, but none with `c i ≤ b i (B i)` for every `i`.
example : (∃ c : (oneObject 10).Contributions, (oneObject 10).IsEnvyFree toZero c) ∧
    ¬ ∃ c : (oneObject 10).Contributions,
      ∀ i, c.amount i ≤ (oneObject 10).bid i (toZero.bundle i) := by
  refine ⟨((oneObject 10).exists_envyFree_of_isUtilitarian (toZero_isUtilitarian 10)).1, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [bid_toZero_zero] at h0
  rw [bid_toZero_one] at h1
  have hsum := c.sum_amount
  rw [Fin.sum_univ_two] at hsum
  change c.amount 0 + c.amount 1 = 10 at hsum
  linarith

end MathlibExtTest.GameTheory.FairDivision.EnvyFreePrices
