/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearFeasibility.FeasibilityBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for bounded solutions of integer linear systems (`LinearFeasibility`): a bounded
rational basic solution of `y₀ + y₁ = 2` (`exists_rat_nonneg_eq_bounded`), a bounded rational
solution of `x ≤ 1` (`exists_rat_le_bounded`), a Farkas certificate for the infeasible system
`x ≤ -1`, `-x ≤ 0` (`exists_farkas_certificate`), feasibility of `x ≤ 0` from that of
`x ≤ 1/10` (`exists_le_of_exists_le_add`), and rationality of feasible integer systems as a
generic consequence. -/

open MathlibExt.Analysis.Convex.LinearFeasibility

namespace MathlibExtTest.Analysis.Convex.LinearFeasibility.FeasibilityBoundsTest

/-- `y₀ + y₁ = 2` with `y ≥ 0` has a rational solution with coordinates at most
`(2 (1 · 2² + 1))² = 100`. -/
example : ∃ y : Fin 2 → ℚ, (∀ j, 0 ≤ y j) ∧ y 0 + y 1 = 2 ∧ ∀ j, y j ≤ 100 := by
  obtain ⟨y, hy0, hy, hle⟩ := exists_rat_nonneg_eq_bounded (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ)
    ![2] 2 (by decide) (by decide)
    ⟨![1, 1], fun j ↦ by fin_cases j <;> simp, fun i ↦ by fin_cases i; simp; norm_num⟩
  refine ⟨y, hy0, ?_, fun j ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using hy 0
  · simpa using hle j

/-- `x ≤ 1` has a rational solution with `|x| ≤ ((2 + 1)(1 + 1))³ = 216`. -/
example : ∃ x : Fin 1 → ℚ, x 0 ≤ 1 ∧ |x 0| ≤ 216 := by
  obtain ⟨x, hx, hle⟩ := exists_rat_le_bounded (!![1] : Matrix (Fin 1) (Fin 1) ℤ) ![1] 1 le_rfl
    (by decide) (by decide) ⟨0, fun i ↦ by fin_cases i; simp⟩
  refine ⟨x, by simpa using hx 0, by simpa using hle 0⟩

/-- The infeasible system `x ≤ -1`, `-x ≤ 0` has a Farkas certificate. -/
example : ∃ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) ∧
    (∀ j, ∑ i, y i * (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) i j = 0) ∧
      ∑ i, y i * (![-1, 0] : Fin 2 → ℝ) i < 0 :=
  exists_farkas_certificate _ _ fun ⟨x, hx⟩ ↦ by
    have h0 := hx 0
    have h1 := hx 1
    simp at h0 h1
    linarith

/-- Since `x ≤ 0 + 1/10` is feasible and `(1/10) · 1 · (1 · (2 · 1² + 1))¹ < 1`, the system
`x ≤ 0` is feasible. -/
example : ∃ x : Fin 1 → ℝ, ∀ i, ∑ j, ((!![1] : Matrix (Fin 1) (Fin 1) ℤ) i j : ℝ) * x j ≤
    ((![0] : Fin 1 → ℤ) i : ℝ) :=
  exists_le_of_exists_le_add _ _ 1 le_rfl (by decide) (by decide) (1 / 10) (by norm_num)
    (by norm_num) ⟨0, fun i ↦ by fin_cases i; simp⟩

/-- A feasible integer inequality system has a rational solution. -/
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (h : ∃ x : Fin n → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i) :
    ∃ x : Fin n → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧ (∀ i j, |A i j| ≤ K) ∧ ∀ i, |b i| ≤ K := by
    refine ⟨1 + ∑ i, ∑ j, (A i j).natAbs + ∑ i, (b i).natAbs, by omega, fun i j ↦ ?_,
      fun i ↦ ?_⟩
    · have h1 : (A i j).natAbs ≤ ∑ j, (A i j).natAbs :=
        Finset.single_le_sum (f := fun j ↦ (A i j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ∑ j, (A i j).natAbs ≤ ∑ i, ∑ j, (A i j).natAbs :=
        Finset.single_le_sum (f := fun i ↦ ∑ j, (A i j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [Int.abs_eq_natAbs]
      omega
    · have h1 : (b i).natAbs ≤ ∑ i, (b i).natAbs :=
        Finset.single_le_sum (f := fun i ↦ (b i).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [Int.abs_eq_natAbs]
      omega
  obtain ⟨x, hx, -⟩ := exists_rat_le_bounded A b K hK.1 hK.2.1 hK.2.2 h
  exact ⟨x, hx⟩

end MathlibExtTest.Analysis.Convex.LinearFeasibility.FeasibilityBoundsTest
