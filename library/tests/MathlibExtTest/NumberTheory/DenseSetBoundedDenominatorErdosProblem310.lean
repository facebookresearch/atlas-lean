/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic
import MathlibExt.NumberTheory.DenseSetBoundedDenominatorErdosProblem310

/-!
# Tests for unit sums with bounded denominators in dense sets

`denseSetBoundedDenominatorSum_holds` is applied to the upper halves `(N / 2, N]`, whose reciprocal
sums stay bounded, and to the odd numbers up to `N`. A last example shows that the bound `1` does
not work for the density `1 / 2`.
-/

namespace MathlibExtTest.NumberTheory.DenseSetBoundedDenominatorErdosProblem310

open MathlibExt.NumberTheory.DenseSetBoundedDenominatorErdosProblem310Wanted

/-- One bound `B` works for all the upper halves `(N / 2, N]`: each has a nonempty subset whose
reciprocal sum is a fraction in `(0, 1]` with denominator at most `B`. -/
example : ∃ B : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ S ⊆ Finset.Ioc (N / 2) N, S.Nonempty ∧
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ B ∧ ∑ n ∈ S, (1 : ℚ) / n = a / b := by
  obtain ⟨B, hB⟩ := denseSetBoundedDenominatorSum_holds (1 / 2) (by norm_num)
  refine ⟨B, fun N hN => ?_⟩
  obtain ⟨S, hS, a, b, ha, hab, hbB, hsum⟩ := hB N hN (Finset.Ioc (N / 2) N)
    (fun n hn => by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega) (by
      rw [Nat.card_Ioc]
      have h : N ≤ 2 * (N - N / 2) := by omega
      have h' : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith)
  refine ⟨S, hS, ?_, a, b, ha, hab, hbB, hsum⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast ha.trans_le hab
  rw [Finset.sum_empty] at hsum
  exact (div_pos ha' hb').ne hsum

/-- At least half of the numbers up to `N` are odd. -/
private theorem le_two_mul_card_odd (N : ℕ) :
    N ≤ 2 * ((Finset.Icc 1 N).filter fun n => n % 2 = 1).card := by
  have h : ((Finset.range ((N + 1) / 2)).image fun i => 2 * i + 1) ⊆
      (Finset.Icc 1 N).filter fun n => n % 2 = 1 := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  have h' := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ fun i j hij => by simpa using hij, Finset.card_range] at h'
  omega

/-- One bound `B` works for all the sets of odd numbers up to `N`. -/
example : ∃ B : ℕ, ∀ N : ℕ, 1 ≤ N → ∃ S : Finset ℕ, (∀ n ∈ S, n ≤ N ∧ n % 2 = 1) ∧
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ B ∧ ∑ n ∈ S, (1 : ℚ) / n = a / b := by
  obtain ⟨B, hB⟩ := denseSetBoundedDenominatorSum_holds (1 / 2) (by norm_num)
  refine ⟨B, fun N hN => ?_⟩
  obtain ⟨S, hS, h⟩ := hB N hN ((Finset.Icc 1 N).filter fun n => n % 2 = 1)
    (Finset.filter_subset _ _) (by
      have h : (N : ℝ) ≤ 2 * (((Finset.Icc 1 N).filter fun n => n % 2 = 1).card : ℝ) := by
        exact_mod_cast le_two_mul_card_odd N
      linarith)
  refine ⟨S, fun n hn => ?_, h⟩
  have := hS hn
  rw [Finset.mem_filter, Finset.mem_Icc] at this
  exact ⟨this.1.2, this.2⟩

/-- The bound `B = 1` fails for the density `1 / 2`: the set `{2} ⊆ {1, 2}` has only the
reciprocal sums `0` and `1 / 2`. -/
example : ¬ ∀ N : ℕ, 1 ≤ N → ∀ A ⊆ Finset.Icc 1 N, (1 / 2 : ℝ) * N ≤ A.card →
    ∃ S ⊆ A, ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ 1 ∧ ∑ n ∈ S, (1 : ℚ) / n = a / b := by
  intro h
  obtain ⟨S, hS, a, b, ha, hab, hb, hsum⟩ := h 2 (by norm_num) {2} (by decide) (by norm_num)
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  rcases Finset.subset_singleton_iff.mp hS with rfl | rfl <;> norm_num at hsum

#print axioms denseSetBoundedDenominatorSum_holds

end MathlibExtTest.NumberTheory.DenseSetBoundedDenominatorErdosProblem310
