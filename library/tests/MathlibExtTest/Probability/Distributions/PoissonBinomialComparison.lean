/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonBinomialComparison
import Mathlib.Tactic

/-! # Binomial comparison at deterministic and unequal interior biases -/

noncomputable section
open ProbabilityTheory ProbabilityTheory.PoissonBinomialComparison Finset
namespace MathlibExtTest.Probability.PoissonBinomialComparison

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev p : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
private lemma valid (i : Fin 4) : p i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> constructor <;> norm_num [p]
private lemma mean : ∑ i, p i = 4 * (half : ℝ) := by norm_num [Fin.sum_univ_succ, p, half]

-- The second difference of the square is 2: both sides of the curvature estimate coincide.
example : (∑ k ∈ range 5, (binomial 4 half).real {k} * (k : ℝ) ^ 2) -
    ∑ k ∈ range 5, poissonBinomialPMF p k * (k : ℝ) ^ 2 = 5 / 8 := by
  have H := binomial_expectation_gap p valid half mean (fun k ↦ (k : ℝ) ^ 2) (l := 2) (u := 2)
    (fun k _ ↦ by push_cast; constructor <;> nlinarith)
  have d : ∑ i, (p i - (half : ℝ)) ^ 2 = 5 / 8 := by norm_num [Fin.sum_univ_succ, p, half]
  dsimp only at H; rw [d] at H; linarith

-- A different, non-strictly convex test: the positive part of the excess over two successes.
private abbrev excess (k : ℕ) : ℝ := (k - 2 : ℕ)
example : ∑ k ∈ range 5, poissonBinomialPMF p k * excess k ≤
    ∑ k ∈ range 5, (binomial 4 half).real {k} * excess k := by
  apply convex_expectation_le_binomial p valid half mean
  intro k hk
  have : k ≤ 2 := by omega
  interval_cases k <;> norm_num [excess]

-- Check a genuinely positive gap by evaluating both laws, not by reusing the inequality.
example : (∑ k ∈ range 5, poissonBinomialPMF p k * excess k) = 3 / 16 ∧
    (∑ k ∈ range 5, (binomial 4 half).real {k} * excess k) = 3 / 8 := by
  have hp : p = (Fin.cons 0 (Fin.cons (1 / 4) (Fin.cons (3 / 4) (fun _ : Fin 1 ↦ (1 : ℝ))))) := by
    funext i; fin_cases i <;> rfl
  rw [hp]
  norm_num [sum_range_succ, excess, poissonBinomialPMF_cons_succ, poissonBinomialPMF_cons_zero,
    poissonBinomialPMF_const, binomial_real_singleton, half, Nat.choose_succ_succ]

-- The equality criterion rejects a nonconstant vector even with deterministic trials.
example : (∑ k ∈ range 5, poissonBinomialPMF p k * (k : ℝ) ^ 2) ≠
    ∑ k ∈ range 5, (binomial 4 half).real {k} * (k : ℝ) ^ 2 := by
  intro h
  have H := (strictConvex_expectation_eq_binomial_iff p valid half mean (fun k ↦ (k : ℝ) ^ 2)
    (by intro k _; push_cast; nlinarith)).1 h 0
  norm_num [p, half] at H

-- Both bounds agree for every quadratic, including negative or zero curvature.
example {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (v : unitInterval) (hs : ∑ i, p i = n * (v : ℝ)) (a b c : ℝ) :
    let f (k : ℕ) := a * (k : ℝ) ^ 2 + b * k + c
    (∑ k ∈ range (n + 1), (binomial n v).real {k} * f k) -
        ∑ k ∈ range (n + 1), poissonBinomialPMF p k * f k = a * ∑ i, (p i - (v : ℝ)) ^ 2 := by
  intro f
  have h := binomial_expectation_gap p hp v hs f (l := 2 * a) (u := 2 * a) (by
    intro k _; dsimp [f]; push_cast; constructor <;> apply le_of_eq <;> ring)
  dsimp only at h; linarith [h.1, h.2]

end MathlibExtTest.Probability.PoissonBinomialComparison
