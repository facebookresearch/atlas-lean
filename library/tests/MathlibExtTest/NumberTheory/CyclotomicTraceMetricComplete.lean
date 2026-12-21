/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicTraceMetricComplete
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.CyclotomicTraceMetricCompleteTest

-- Positive test for `sum_sq_sub_mul_sq_sub_box` at `p = 3`, `N = 1` (sum equals `936`).
example :
    ∑ i : Fin (3 - 1), ∑ j : Fin (3 - 1),
      ∑ a ∈ Fintype.piFinset (fun _ : Fin (3 - 1) => Finset.Icc (-(1 : ℤ)) 1),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin (3 - 1) => Finset.Icc (-(1 : ℤ)) 1),
          (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) = 936 := by
  have h := sum_sq_sub_mul_sq_sub_box 3 (by decide) 1
  norm_num at h
  simpa using h

-- Positive test for `cyclotomicDistMoment_four` at `p = 3`, `N = 1` (`1208 / 3`).
example (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {3} ℚ K] :
    cyclotomicDistMoment 3 K 1 4 = 1208 / 3 := by
  rw [cyclotomicDistMoment_four (p := 3) (K := K) (by decide) 1]
  norm_num

-- Positive test for `exists_cyclotomicDist_variance_le` instantiated at `p = 3`, `N = 1`.
example (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {3} ℚ K] :
    ∃ C : ℝ,
      (∑ a ∈ cyclotomicBox 3 1, ∑ b ∈ cyclotomicBox 3 1,
          (cyclotomicTraceDist 3
              (cyclotomicLatticePoint K a)
              (cyclotomicLatticePoint K b) ^ 2 -
            2 / 3 * (3 : ℝ) ^ 3 * (1 : ℕ) ^ 2) ^ 2) /
        ((cyclotomicBox 3 1).card : ℝ) ^ 2 ≤
        C * ((3 : ℝ) ^ 5 * (1 : ℕ) ^ 4 + (3 : ℝ) ^ 6 * (1 : ℕ) ^ 3) := by
  obtain ⟨C, hC⟩ := exists_cyclotomicDist_variance_le
  exact ⟨C, hC 3 1 ⟨by decide⟩ K (by decide) le_rfl⟩

-- Positive test for `cyclotomicBox_almost_equidistant` instantiated at `ε = 1 / 2`.
example :
    ∃ A : ℕ, ∀ p N : ℕ, ∀ (_ : NeZero p) (K : Type) [Field K] [CharZero K]
      [IsCyclotomicExtension {p} ℚ K], p.Prime → A < p → A < N →
      ((((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter fun ab =>
          (1 / 2 : ℝ) < |cyclotomicTraceDist p (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * N * p * √(p - 1 : ℝ)) - 1 / √6|).card : ℝ)) <
        (1 / 2 : ℝ) * ((cyclotomicBox p N).card : ℝ) ^ 2 :=
  cyclotomicBox_almost_equidistant (1 / 2) (by norm_num)

-- Positive test for `exists_cyclotomicBox_deviation_le` at `ε = 1 / 2`, `p = 3`, `N = 1`.
example (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {3} ℚ K] :
    ∃ C : ℝ,
      ((((cyclotomicBox 3 1 ×ˢ cyclotomicBox 3 1).filter fun ab =>
          (1 / 2 : ℝ) < |cyclotomicTraceDist 3
              (cyclotomicLatticePoint K ab.1)
              (cyclotomicLatticePoint K ab.2) /
            (2 * (1 : ℕ) * ((3 : ℕ) * √(3 : ℝ))) - 1 / √6|).card : ℝ)) /
        ((cyclotomicBox 3 1).card : ℝ) ^ 2 ≤
        C / (1 / 2 : ℝ) ^ 2 * (1 / (3 : ℕ) + 1 / (1 : ℕ)) := by
  obtain ⟨C, hC⟩ := exists_cyclotomicBox_deviation_le
  exact ⟨C, hC (1 / 2) (by norm_num) 3 1 ⟨by decide⟩ K (by decide) le_rfl⟩

-- Negative boundary test for `sum_sq_sub_mul_sq_sub_box`:
-- dropping `hp : p.Prime` at `p = 0`, `N = 1` makes the LHS `0` while the RHS is `-4 / 9`.
example :
    ∑ i : Fin (0 - 1), ∑ j : Fin (0 - 1),
      ∑ a ∈ Fintype.piFinset (fun _ : Fin (0 - 1) => Finset.Icc (-(1 : ℤ)) 1),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin (0 - 1) => Finset.Icc (-(1 : ℤ)) 1),
          (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) ≠
      (2 * (1 : ℕ) + 1) ^ (2 * (0 - 1)) * (2 / 45 * (1 : ℕ) * ((1 : ℕ) + 1) * ((0 : ℚ) - 1) *
        (10 * (1 : ℕ) ^ 2 * (0 : ℕ) + 4 * (1 : ℕ) ^ 2 + 10 * (1 : ℕ) * (0 : ℕ) +
          4 * (1 : ℕ) - 3)) := by
  have hlhs :
      ∑ i : Fin (0 - 1), ∑ j : Fin (0 - 1),
        ∑ a ∈ Fintype.piFinset (fun _ : Fin (0 - 1) => Finset.Icc (-(1 : ℤ)) 1),
          ∑ b ∈ Fintype.piFinset (fun _ : Fin (0 - 1) => Finset.Icc (-(1 : ℤ)) 1),
            (((a i - b i) ^ 2 * (a j - b j) ^ 2 : ℤ) : ℚ) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [hlhs]
  norm_num

end MetaMathlibExt.CyclotomicTraceMetricCompleteTest
