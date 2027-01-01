/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SamplingUntilSuccesses

@[expose] public section

/-!
# Tests for sampling until successes

* With $p = 1$ and $k \ge 3$, the $k$-th success comes at attempt $k$ with probability $1$, the
  estimate is $1$ there, and its mean squared error is $0$.
* With two successes, $1/(N - 1)$ is an unbiased estimate of $p$.
* With three successes, a cap of six attempts and $p = 1/3$, the part of the mean reported before
  the cap is $131/729$, the part reported at the cap is $112/729$, and they add up to $1/3$.
* With three successes and $p = 1/2$, the mean of $1/((N - 1)(N - 2))$ is $1/8$.
* With $27$ successes the relative standard error is at most $1/5$ for every $p$ with $0 < p \le 1$.
* With $27$ successes and $p = 1/100$ the mean number of attempts is $2700$, a case of the known
  mean $k/p$.
* For $k \ge 1$ and $0 < p \le 1$, $N/k$ is an unbiased estimate of $1/p$, from the same mean.
* With one success and $p = 1/2$, the mean of $1/N$ is larger than $1/2$.
* With $100$ attempts and $p = 1/100$, the variance of the share of successes divided by $p^2$ is
  $99/100$.
-/

open Finset ProbabilityTheory MeasureTheory
open scoped unitInterval
open MathlibExt.Probability.Statistics.SamplingUntilSuccesses

namespace MathlibExtTest.Probability.Statistics.SamplingUntilSuccesses

/-- With $p = 1$ the $k$-th success comes at attempt $k$ with probability $1$, where the estimate
$(k - 1)/(N - 1)$ is $1$, and its mean squared error is $0$. -/
example (k : ℕ) (hk : 3 ≤ k) :
    negBinomialTrialsPMF k 1 k = 1 ∧ ((k : ℝ) - 1) / ((k : ℝ) - 1) = 1 ∧
    ∑' n : ℕ, (((k : ℝ) - 1) / ((n : ℝ) - 1) - 1) ^ 2 * negBinomialTrialsPMF k 1 n = 0 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by rw [negBinomialTrialsPMF_self, one_pow], div_self (by linarith), ?_⟩
  obtain ⟨-, hs, hle, -⟩ := relative_precision hk one_pos le_rfl
  refine le_antisymm (by simpa using hle) (tsum_nonneg fun n => mul_nonneg (sq_nonneg _) ?_)
  exact negBinomialTrialsPMF_nonneg k zero_le_one le_rfl n

/-- With two successes, $1/(N - 1)$ is an unbiased estimate of $p$. -/
example (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) - 1) * negBinomialTrialsPMF 2 p n) p := by
  have h := unbiased_rate (le_refl 2) hp hp1
  norm_num at h ⊢
  exact h

/-- With three successes, a cap of six attempts and $p = 1/3$, the part of the mean reported before
the cap is $131/729$, the part reported at the cap is $112/729$, and they add up to $1/3$. -/
example :
    ∑ n ∈ range (6 + 1), (((3 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF 3 (1 / 3) n =
      131 / 729 ∧
    ∑ s ∈ range 3, (s : ℝ) / ((6 : ℕ) : ℝ) *
      (((6 : ℕ).choose s : ℝ) * (1 / 3) ^ s * (1 - 1 / 3) ^ (6 - s)) = 112 / 729 ∧
    ∑ n ∈ range (6 + 1), (((3 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) * negBinomialTrialsPMF 3 (1 / 3) n +
      ∑ s ∈ range 3, (s : ℝ) / ((6 : ℕ) : ℝ) *
        (((6 : ℕ).choose s : ℝ) * (1 / 3) ^ s * (1 - 1 / 3) ^ (6 - s)) = 1 / 3 := by
  refine ⟨?_, ?_, capped_rate (by norm_num) (by norm_num) (1 / 3)⟩
  · simp only [sum_range_succ, sum_range_zero, negBinomialTrialsPMF]
    norm_num [Nat.choose]
  · simp only [sum_range_succ, sum_range_zero]
    norm_num [Nat.choose]

/-- With three successes and $p = 1/2$, the mean of $1/((N - 1)(N - 2))$ is $1/8$. -/
example : HasSum (fun n : ℕ => 1 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
    negBinomialTrialsPMF 3 (1 / 2) n) (1 / 8) := by
  have h := (relative_precision (le_refl 3) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1
  norm_num at h ⊢
  exact h

/-- With $27$ successes the relative standard error of $(k - 1)/(N - 1)$ is at most $1/5$ for every
$p$ with $0 < p \le 1$. -/
example (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    √(∑' n : ℕ, ((((27 : ℕ) : ℝ) - 1) / ((n : ℝ) - 1) - p) ^ 2 *
      negBinomialTrialsPMF 27 p n) / p ≤ 1 / 5 := by
  have h := (relative_precision (by norm_num : 3 ≤ 27) hp hp1).2.2.2
  have e : √(((27 : ℕ) : ℝ) - 2) = 5 := by
    rw [show (((27 : ℕ) : ℝ) - 2) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h
  exact h

/-- With $27$ successes and $p = 1/100$, the mean number of attempts is $2700$. -/
example : HasSum (fun n : ℕ => (n : ℝ) * negBinomialTrialsPMF 27 (1 / 100) n) 2700 := by
  have h := hasSum_mul_negBinomialTrialsPMF (r := 27) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
  norm_num at h
  exact h

/-- The number of attempts divided by $k$ is an unbiased estimate of $1/p$, for $k \ge 1$ and
$0 < p \le 1$. -/
example (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => (n : ℝ) / k * negBinomialTrialsPMF k p n) (1 / p) := by
  have h := (hasSum_mul_negBinomialTrialsPMF hk hp hp1).div_const (k : ℝ)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (k : ℝ) / p / k = 1 / p by field_simp] at h
  exact h.congr_fun fun n => by ring

/-- With one success and $p = 1/2$, the mean of $1/N$ is larger than $1/2$. -/
example : (1 : ℝ) / 2 < ∑' n : ℕ, ((1 : ℕ) : ℝ) / n * negBinomialTrialsPMF 1 (1 / 2) n :=
  (share_biased_upward le_rfl (by norm_num) (by norm_num)).2

/-- With $100$ attempts and $p = 1/100$, the variance of the share of successes divided by $p^2$
is $99/100$. -/
example : Var[fun x : ℝ => x / (100 : ℕ); Bin(ℝ, 100, ⟨1 / 100, by norm_num, by norm_num⟩)] /
    ((1 / 100 : ℝ)) ^ 2 = 99 / 100 := by
  have h := (fixed_attempts (p := ⟨1 / 100, by norm_num, by norm_num⟩) (by norm_num)
    (HasLaw.id (μ := Bin(ℝ, 100, ⟨1 / 100, by norm_num, by norm_num⟩)))).1
  simp only [id] at h
  rw [h]
  norm_num

end MathlibExtTest.Probability.Statistics.SamplingUntilSuccesses
