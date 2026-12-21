/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.ShiftedPrimeLargestFactorTotientNonincreasingRunLengthIsEquivalent

/-! # Tests for nonincreasing totient runs -/

open Filter Topology

/-- A concrete nonincreasing run: `φ(103) = 102 ≥ φ(104) = 48 ≥ φ(105) = 48`. -/
example : ∀ i ∈ Finset.Ico 1 3, Nat.totient (102 + i + 1) ≤ Nat.totient (102 + i) := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi
  interval_cases i <;> decide

/-- The normalized run length tends to `1`. -/
example : Tendsto (fun x : ℝ => ((sSup {k : ℕ | ∃ n : ℕ, ((n + k : ℕ) : ℝ) ≤ x ∧
    ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)} : ℕ) : ℝ) /
      (Real.log^[3] x / Real.log^[6] x)) atTop (𝓝 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
    MetaMathlibExt.totient_nonincreasing_run_length_isEquivalent
  filter_upwards [(Real.tendsto_log_atTop.iterate 3).eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.iterate 6).eventually (eventually_gt_atTop 0)] with x h₃ h₆
  exact (div_pos h₃ h₆).ne'

/-- The run length is `O(log₃ x / log₆ x)`. -/
example : (fun x : ℝ => ((sSup {k : ℕ | ∃ n : ℕ, ((n + k : ℕ) : ℝ) ≤ x ∧
    ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)} : ℕ) : ℝ))
    =O[atTop] fun x : ℝ => Real.log^[3] x / Real.log^[6] x :=
  MetaMathlibExt.totient_nonincreasing_run_length_isEquivalent.isBigO

/-- Conversely, `log₃ x / log₆ x` is `O` of the run length. -/
example : (fun x : ℝ => Real.log^[3] x / Real.log^[6] x) =O[atTop]
    fun x : ℝ => ((sSup {k : ℕ | ∃ n : ℕ, ((n + k : ℕ) : ℝ) ≤ x ∧
      ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)} : ℕ) : ℝ) :=
  MetaMathlibExt.totient_nonincreasing_run_length_isEquivalent.isBigO_symm
