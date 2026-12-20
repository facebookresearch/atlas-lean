/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.FurtherSubsequenceCriterion
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests of the further-subsequence criterion -/

open Filter Set Topology Metric Subsequence

namespace FurtherSubsequenceCriterionTest

private noncomputable def reciprocal (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private lemma hrec : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma further (i : ℕ → ℕ) (hi : StrictMono i) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (fun k ↦ reciprocal (i (j k))) atTop (𝓝 0) :=
  (tendsto_iff_all_subseq_have_further_subseq reciprocal 0).mp hrec i hi

example : Tendsto reciprocal atTop (𝓝 0) :=
  (tendsto_iff_all_subseq_have_further_subseq reciprocal 0).mpr further

example : Bornology.IsBounded (range reciprocal) ∧ Tendsto reciprocal atTop (𝓝 0) :=
  bounded_and_tendsto_of_further_subsequences reciprocal 0 further

-- A bounded sequence may have a convergent subsequence without all subsequences having one
-- with the prescribed limit. The all-ones subsequence of this sequence rules out limit zero.
private def parity (n : ℕ) : ℝ := if Even n then 0 else 1

example : ¬ ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
    Tendsto (fun k ↦ parity (i (j k))) atTop (𝓝 0) := by
  intro hall
  have ho : StrictMono (fun k : ℕ ↦ 2 * k + 1) := by intro i j hij; dsimp; omega
  obtain ⟨j, _, hj⟩ := hall _ ho
  have h₁ : Tendsto (fun k ↦ parity (2 * j k + 1)) atTop (𝓝 1) := by simp [parity]
  exact one_ne_zero (tendsto_nhds_unique h₁ hj)

private lemma nat_unbounded : ¬ Bornology.IsBounded (range (Nat.cast : ℕ → ℝ)) := by
  apply (unbounded_range_iff_exists_strictMono_dist_gt (Nat.cast : ℕ → ℝ) 0).mpr
  refine ⟨Nat.succ, (fun _ _ hij ↦ Nat.succ_lt_succ hij), fun k ↦ ?_⟩
  simp [Real.dist_eq, abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]

-- The forward direction also finds an escaping selector relative to a different fixed center.
example : ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ k : ℕ, (k : ℝ) < dist (i k : ℝ) 100 :=
  (unbounded_range_iff_exists_strictMono_dist_gt (Nat.cast : ℕ → ℝ) 100).mp nat_unbounded

end FurtherSubsequenceCriterionTest
