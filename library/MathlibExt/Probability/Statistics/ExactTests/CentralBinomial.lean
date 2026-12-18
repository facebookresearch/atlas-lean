/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
import Mathlib.Tactic.Linarith

/-!
# The central two-sided exact binomial test

The two tails both include the observation. Doubling the smaller tail and capping at one
is different from ordering outcomes by their probability mass. We connect this definition
to the binomial sums, the validity theorem for counts and the Clopper–Pearson endpoints.

For `x ≤ n` and `0 < α < 1` there are two distinct inversions (the weak one also holds for
`α = 1`). The **closed** interval is the weak superlevel set of the p-value. When the test
rejects equality, the nonrejection set omits the endpoints solving a tail equation, but keeps
the natural boundary at zero or at one when appropriate.

## References

* [M. P. Fay, *Two-sided exact tests and matching confidence intervals for discrete data*
  (pp. 53–54)][fay2010twoSided].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExt.Probability.Statistics.ExactTests

/-- **Central two-sided p-value of the exact binomial test.** For `x` successes in `n` trials
(`0 ≤ x ≤ n`) and null probability `p ∈ [0,1]`, take twice the smaller of `P(X ≥ x)` and
`P(X ≤ x)` under `X ~ Bin(n,p)`, capped at one. Reject at a real level `α` if the result
is at most `α`. The definition extends to all natural counts by the same tail formula.

Source: [M. P. Fay, *Two-sided exact tests and matching confidence intervals for discrete data*
(Overview of two-sided exact tests, p. 53; Binomial: one-sample, p. 54)][fay2010twoSided]. -/
noncomputable def centralBinomialPValue (n : ℕ) (p : unitInterval) (x : ℕ) : ℝ :=
  min 1 (2 * min (upperTail (binomial n p) x) (lowerTail (binomial n p) x))

/-- For `x ≤ n` both sums include the observed count. The powers use `0 ^ 0 = 1`, including
for a point-mass null and for a sample of size zero. -/
theorem centralBinomialPValue_eq_sums (n : ℕ) (p : unitInterval) (x : ℕ) :
    centralBinomialPValue n p x = min 1 (2 * min
      (∑ k ∈ Finset.Icc 0 x, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))
      (∑ k ∈ Finset.Icc x n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k))) := by
  have hl : lowerTail (binomial n p) x =
      ∑ k ∈ Finset.Icc 0 x, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
    have hs : {j : ℕ | j ≤ x} = (↑(Finset.Icc 0 x) : Set ℕ) := by ext; simp
    rw [lowerTail, hs, ← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun k _ => binomial_real_singleton n k p
  rw [centralBinomialPValue, upperTail_binomial, hl, binomTail, min_comm (∑ k ∈ _, _)]

/-- The central test is valid at every null probability, including zero and one. -/
theorem isValidPValue_centralBinomialPValue {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {p : unitInterval} {X : Ω → ℕ} (hX : HasLaw X (binomial n p) μ) :
    IsValidPValue μ (fun ω => centralBinomialPValue n p (X ω)) :=
  isValidPValue_twoSided hX

/-- Evaluation using only the upper-tail polynomial and the next cutoff. -/
theorem centralBinomialPValue_eq_binomTail (n : ℕ) (p : unitInterval) (x : ℕ) :
    centralBinomialPValue n p x =
      min 1 (2 * min (binomTail n x p) (1 - binomTail n (x + 1) p)) := by
  rw [centralBinomialPValue, upperTail_binomial]
  change min 1 (2 * min _ ((binomial n p).real (Iic x))) = _
  rw [binomial_real_Iic]

/-- Rejection at any real level: at or above one the cap already suffices; otherwise at
least one inclusive tail must be at most half the level. -/
theorem centralBinomialPValue_le_iff (n : ℕ) (p : unitInterval) (x : ℕ) (α : ℝ) :
    centralBinomialPValue n p x ≤ α ↔ 1 ≤ α ∨
      lowerTail (binomial n p) x ≤ α / 2 ∨ upperTail (binomial n p) x ≤ α / 2 := by
  rw [centralBinomialPValue, min_le_iff, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    min_le_iff]
  exact or_congr Iff.rfl or_comm

/-- For `x ≤ n` and `0 < α ≤ 1`, the **closed** Clopper–Pearson interval is exactly the
set of null probabilities with central p-value at least `α`. Derived here from the two
one-sided inversion theorems. -/
theorem le_centralBinomialPValue_iff {n x : ℕ} (hx : x ≤ n) (p : unitInterval) {α : ℝ}
    (h₀ : 0 < α) (h₁ : α ≤ 1) :
    α ≤ centralBinomialPValue n p x ↔
      (p : ℝ) ∈ Icc (clopperPearsonLower n x α) (clopperPearsonUpper n x α) := by
  have h₂ : α < 2 := by linarith
  rw [centralBinomialPValue_eq_binomTail, le_min_iff, and_iff_right h₁,
    mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2), le_min_iff, Set.mem_Icc,
    clopperPearsonLower_le_iff hx h₀ h₂ p.2, le_clopperPearsonUpper_iff hx h₀ h₂ p.2]

/-- **Nonrejection with equality counted as rejection.** For `x ≤ n` and `0 < α < 1`,
the null probability must be strictly between the Clopper–Pearson endpoints, except that
there is no lower restriction at `x = 0` and no upper restriction at `x = n`. In particular
there is neither restriction if `n = x = 0`. Derived here by strict tail monotonicity. -/
theorem lt_centralBinomialPValue_iff {n x : ℕ} (hx : x ≤ n) (p : unitInterval) {α : ℝ}
    (h₀ : 0 < α) (h₁ : α < 1) :
    α < centralBinomialPValue n p x ↔
      (x = 0 ∨ clopperPearsonLower n x α < (p : ℝ)) ∧
      (x = n ∨ (p : ℝ) < clopperPearsonUpper n x α) := by
  have h₂ : α < 2 := by linarith
  rw [centralBinomialPValue_eq_binomTail, lt_min_iff, and_iff_right h₁,
    mul_comm, ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), lt_min_iff]
  apply and_congr
  · rcases Nat.eq_zero_or_pos x with rfl | h
    · rw [binomTail_zero]
      exact iff_of_true (by linarith) (Or.inl rfl)
    rw [or_iff_right h.ne', ← binomTail_clopperPearsonLower h hx h₀ h₂]
    exact (strictMonoOn_binomTail h hx).lt_iff_lt (clopperPearsonLower_mem_Icc n x α) p.2
  · rcases hx.eq_or_lt with rfl | h
    · rw [binomTail_of_lt (Nat.lt_succ_self x)]
      exact iff_of_true (by linarith) (Or.inl rfl)
    rw [or_iff_right h.ne, ← binomTail_clopperPearsonUpper h h₀ h₂, sub_lt_sub_iff_left]
    exact (strictMonoOn_binomTail (Nat.le_add_left 1 x) h).lt_iff_lt p.2
      (clopperPearsonUpper_mem_Icc n x α)

end MathlibExt.Probability.Statistics.ExactTests
