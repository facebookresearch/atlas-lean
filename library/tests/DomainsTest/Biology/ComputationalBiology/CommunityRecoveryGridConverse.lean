/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryGridConverse
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tests for the converse of the information limit on grids

Without any samples (`λ = 0`), the expected sample size `0` is eventually below half the
threshold on the grids with radius `(k²) ^ (1/4)` and error rate `1/4`, so the worst-case error
probability of every sequence of estimators tends to `1`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CommunityRecoveryGridConverse

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted
open MathlibExt.InformationTheory
open scoped NNReal

/-- The error rate `1/4` as a point of `[0, 1]`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- With no samples, every sequence of estimators on the grids with radius `(k²) ^ (1/4)` has
worst-case error probability tending to `1`. -/
example (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))).edgeSet →
      SampleList Bool) → Fin k × Fin k → Bool) :
    Tendsto (fun k => worstCaseError
      (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) 0 quarter) (ψ k))
      atTop (𝓝 1) := by
  have h0 : (0 : ℝ) < quarter := by simp [quarter]
  have h1 : (quarter : ℝ) < 1 / 2 := by simp [quarter]; norm_num
  refine gridGraph_worstCaseError_tendsto_one (θ := quarter) h0 h1 (β := 1 / 4) (by norm_num)
    (by norm_num) (ε := 1 / 2) (by norm_num) (fun _ => 0) ?_ ψ
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hk' : (1 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk2
  have hexp : Real.exp (-bernoulliKL (1 / 2) (quarter : ℝ)) < 1 := by
    have hne : (quarter : ℝ) ≠ 1 / 2 := h1.ne
    have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr (bernoulliKL_half_pos h0 (by linarith) hne))
    rwa [Real.exp_zero] at this
  have hthr : 0 < gridThreshold (k ^ 2) (1 / 4) quarter := by
    unfold gridThreshold
    have hmax : (0 : ℝ) < max (1 / 2) (4 * (1 / 4)) := lt_max_of_lt_left (by norm_num)
    exact div_pos (mul_pos (mul_pos hmax (by linarith)) (Real.log_pos hk')) (by linarith)
  simp only [sampleSize, NNReal.coe_zero, zero_mul]
  linarith

end DomainsTest.Biology.ComputationalBiology.CommunityRecoveryGridConverse
