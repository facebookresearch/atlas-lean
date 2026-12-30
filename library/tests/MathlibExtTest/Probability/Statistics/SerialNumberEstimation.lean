/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SerialNumberEstimation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the estimation of N from a uniform k-subset of 1, …, N

* The sample $\{1, 2, 3, 60\}$ of $k = 4$ serials: the estimate from the largest serial is
  $(1 + 1/4) \cdot 60 - 1 = 74$, the estimate from the mean is $2 \cdot 66/4 - 1 = 32$, less than
  the serial $60$ seen.
* For a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$, the variance of the
  estimator from the largest serial is $3/(k + 2)$ times the variance of the estimator from the
  mean, and $3/(k + 2) \le 1$.

The second example assumes $k \ge 1$ and $N \ge k$; the first assumes nothing.
-/

namespace MathlibExtTest.Probability.Statistics.SerialNumberEstimation

open Finset MathlibExt.Probability.Statistics.SerialNumberEstimation
open scoped BigOperators

/-- The sample $\{1, 2, 3, 60\}$: the estimate $(1 + 1/4) \cdot 60 - 1 = 74$ from the largest
serial, and the estimate $2 \cdot 66/4 - 1 = 32$ from the mean, less than the largest serial
$60$. -/
example : (1 + 1 / (4 : ℝ)) * (({1, 2, 3, 60} : Finset ℕ).sup id : ℕ) - 1 = 74 ∧
    2 * (∑ x ∈ ({1, 2, 3, 60} : Finset ℕ), (x : ℝ)) / 4 - 1 = 32 ∧
    2 * (∑ x ∈ ({1, 2, 3, 60} : Finset ℕ), (x : ℝ)) / 4 - 1 <
      (({1, 2, 3, 60} : Finset ℕ).sup id : ℕ) := by
  have hsup : ({1, 2, 3, 60} : Finset ℕ).sup id = 60 := by decide
  have hsum : ∑ x ∈ ({1, 2, 3, 60} : Finset ℕ), (x : ℝ) = 66 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  rw [hsup, hsum]
  norm_num

/-- For a uniform $k$-subset of $\{1, \dots, N\}$ with $k \ge 1$ and $N \ge k$, the variance of
$(1 + 1/k)M - 1$ is $3/(k + 2)$ times the variance of $2\bar S - 1$, and $3/(k + 2) \le 1$. -/
example {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    𝔼 S ∈ (Icc 1 N).powersetCard k, ((1 + 1 / (k : ℝ)) * (S.sup id : ℕ) - 1 - N) ^ 2 =
      3 / ((k : ℝ) + 2) *
        𝔼 S ∈ (Icc 1 N).powersetCard k, (2 * (∑ x ∈ S, (x : ℝ)) / k - 1 - N) ^ 2 ∧
    3 / ((k : ℝ) + 2) ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [(largest_estimator hk hkN).2.2, (mean_estimator hk hkN).2]
  refine ⟨?_, by rw [div_le_one (by linarith)]; linarith⟩
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp

end MathlibExtTest.Probability.Statistics.SerialNumberEstimation
