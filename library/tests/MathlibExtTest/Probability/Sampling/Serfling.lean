/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.Serfling
import Mathlib.Tactic

/-!
# Checks of the finite-population corrections

Labels are distinct but values need not be. With five zeros and five ones, a nine-label
sample has an upper mean deviation of $1/18$ in exactly half the cases. At ten labels the
same positive-deviation event is empty.
-/

namespace MathlibExtTest.Serfling

open Finset Finset.Serfling Real

example : correction 10 1 = 1 ∧ correction 10 5 = 3 / 5 ∧
    correction 10 9 = 1 / 9 ∧ correction 10 10 = 0 := by
  norm_num [correction]

-- At N=5 and n=2, keeping the exact reveal sum is strictly better than the relaxed factor.
example : min (revealCost 3 2) (revealCost 2 3) = 25 / 16 ∧
    min (revealCost 3 2) (revealCost 2 3) < 2 * correction 5 2 := by
  norm_num [revealCost, sum_range_succ, correction]

-- Draw two of three labels with values 1, 0, 0. After the first draw reveals the 1,
-- the last draw is constant although its reveal coefficient is 1 and the original range is 1.
example :
    let value := fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0
    let rest := (Finset.univ : Finset (Fin 3)).erase 0
    (∀ i ∈ rest, value i = 0) ∧ revealCost 1 1 = 1 := by
  dsimp only
  constructor
  · intro i hi; exact ite_eq_right (Finset.ne_of_mem_erase hi)
  · norm_num [revealCost, sum_range_succ]

private def bit (i : ℕ) := if i < 5 then 1 else (0 : ℕ)
private abbrev pop := range 10
private lemma count_all : ∑ i ∈ pop, bit i = 5 := by decide +kernel

-- The correction gives exp(-1/2), instead of exp(-1/18) from the uncorrected bound.
example :
    let A := (pop.powersetCard 9).filter (fun t ↦ 5 ≤ ∑ i ∈ t, bit i)
    (A.card : ℝ) / Nat.choose 10 9 = 1 / 2 ∧ (A.card : ℝ) / Nat.choose 10 9 ≤ exp (-1 / 2) ∧
      exp (-1 / 2) < exp (-1 / 18) := by
  let A := (pop.powersetCard 9).filter (fun t ↦ 5 ≤ ∑ i ∈ t, bit i)
  have exactCount : A.card = 5 := by decide +revert +kernel
  have range01 (i : ℕ) (_ : i ∈ pop) : (bit i : ℝ) ∈ Set.Icc 0 1 := by
    unfold bit; split_ifs <;> norm_num
  have H := upper_tail pop (fun i ↦ (bit i : ℝ)) (n := 9) (by decide) (by decide) (by norm_num)
    range01 (by norm_num : (0 : ℝ) < 1 / 18)
  have total : ∑ i ∈ pop, (bit i : ℝ) = 5 := by exact_mod_cast count_all
  rw [total, card_range] at H
  have eq : (pop.powersetCard 9).filter (fun t ↦ (9 : ℝ) * (1 / 18) ≤
      (∑ i ∈ t, (bit i : ℝ)) - 9 * (5 / 10)) = A := by
    apply filter_congr; intro t _; rw [← Nat.cast_sum]; constructor <;> intro h
    · exact_mod_cast (by linarith : (5 : ℝ) ≤ ↑(∑ i ∈ t, bit i))
    · have h' : (5 : ℝ) ≤ ↑(∑ i ∈ t, bit i) := by exact_mod_cast h
      linarith
  change (A.card : ℝ) / _ = _ ∧ (A.card : ℝ) / _ ≤ _ ∧ _
  refine ⟨by rw [exactCount]; norm_num [Nat.choose], ?_, exp_lt_exp.mpr (by norm_num)⟩
  rw [show ((9 : ℕ) : ℝ) = 9 by norm_num, show ((10 : ℕ) : ℝ) = 10 by norm_num, eq] at H
  rw [ite_eq_right (by decide : ¬9 = 10),
    show correction 10 9 = 1 / 9 by norm_num [correction]] at H
  refine H.trans_eq (congrArg exp ?_); norm_num

-- The census is deterministic for any values; non-strict tails at a positive threshold
-- are empty, not merely bounded by exp(0) from totalized division.
example (c : ℕ → ℝ) (bounds : ∀ i ∈ pop, c i ∈ Set.Icc (-2) 3) :
    (((pop.powersetCard 10).filter fun t ↦ (1 : ℝ) ≤ |(∑ i ∈ t, c i)
      - (∑ i ∈ pop, c i)|).card : ℝ) = 0 := by
  have h := two_sided_tail pop c (n := 10) (by decide) (by decide) (by norm_num)
    bounds (by norm_num : (0 : ℝ) < 1 / 10)
  rw [card_range, ite_eq_left rfl, Nat.choose_self, Nat.cast_one, div_one] at h
  simp only [Nat.cast_ofNat, show (10 : ℝ) * (1 / 10) = 1 by norm_num] at h
  have z : ∀ t : Finset ℕ, 10 * ((∑ i ∈ pop, c i) / (10 : ℝ)) = ∑ i ∈ pop, c i := fun _ ↦ by ring
  simp only [z ∅] at h; exact le_antisymm h (by positivity)


-- The ratio of counts is also an actual probability. With the non-strict threshold
-- exactly five labelled subsets qualify, even though only two distinct values occur.
example [MeasurableSpace (Finset ℕ)] [MeasurableSingletonClass (Finset ℕ)] :
    let S := pop.powersetCard 9
    let A := S.filter (fun t ↦ 5 ≤ ∑ i ∈ t, bit i)
    (ProbabilityTheory.uniformOn (S : Set (Finset ℕ))).real (A : Set (Finset ℕ)) = 1 / 2 := by
  classical
  let S := pop.powersetCard 9
  let A := S.filter (fun t ↦ 5 ≤ ∑ i ∈ t, bit i)
  have a : A.card = 5 := by decide +revert +kernel
  have b : S.card = 10 := by rw [card_powersetCard, card_range]; decide
  change ((ProbabilityTheory.uniformOn (S : Set (Finset ℕ))).real A) = _
  rw [MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_apply_finset,
    inter_eq_right.mpr (show A ⊆ S from filter_subset ..), a, b, ENNReal.toReal_div]
  norm_num

end MathlibExtTest.Serfling
