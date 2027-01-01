/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.QuantileGreedyAction
import Mathlib.Tactic.NormNum

/-!
# Tests for choosing actions by a quantile of the return

* With $\alpha = 1$ the chance node has no other branch, and its $\tau$-quantile is that of $F$.
* At $\tau = \alpha = 1/2$, with $F$ the point mass at $0$ and $b = 5$, the median is $0$: the
  formula with $q_1(F)$ read as $+\infty$ would give $5$.
* With $M = 0$ the choice by the median from the decision loses $9/10$ in the median of the whole
  return.
* For the point masses at $0$ and $1$, the largest median over all mixtures is $1$.

The first example holds for every probability law $F$, value $b$ and level $0 < \tau < 1$, taken as
variables; every hypothesis of the other examples is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.QuantileGreedy

open MeasureTheory ProbabilityTheory Finset MathlibExt.Analysis.Convex.ConstrainedOptimization
open Cslib.Algorithms.Lean.MarkovDecision.QuantileGreedy

private lemma cdf_dirac' (b x : ℝ) : cdf (Measure.dirac b) x = if b ≤ x then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : b ≤ x <;> simp [h]

private lemma cdfQuantile_dirac' (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    cdfQuantile (Measure.dirac c) τ = c := by
  refine le_antisymm ((cdfQuantile_le_iff _ hτ).2 (by simp [cdf_dirac', hτ.2.le])) ?_
  by_contra h
  have h1 := (cdfQuantile_le_iff (Measure.dirac c) hτ).1 le_rfl
  rw [cdf_dirac', ite_eq_right (by linarith)] at h1
  linarith [hτ.1]

/-- With $\alpha = 1$ the chance node has no other branch: its $\tau$-quantile is that of $F$. -/
example (F : Measure ℝ) [IsProbabilityMeasure F] (b : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    cdfQuantile (ENNReal.ofReal 1 • F + ENNReal.ofReal (1 - 1) • Measure.dirac b) τ =
      cdfQuantile F τ := by
  rw [(cdfQuantile_chanceNode F one_pos le_rfl b hτ).2.1 hτ.2 (by linarith [hτ.1])]
  simp

/-- At $\tau = \alpha = 1/2$, with $F$ the point mass at $0$ and $b = 5$, the median is $0$. -/
example : cdfQuantile (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - 1 / 2) • Measure.dirac 5) (1 / 2) = 0 := by
  have h := (cdfQuantile_chanceNode (Measure.dirac (0 : ℝ)) (α := 1 / 2) (by norm_num)
    (by norm_num) 5 (τ := 1 / 2) ⟨by norm_num, by norm_num⟩).1
  refine le_antisymm ((h 0).2 (Or.inl ⟨by norm_num, by norm_num [cdf_dirac']⟩)) ?_
  by_contra hq
  rcases (h _).1 le_rfl with ⟨_, h1⟩ | ⟨h1, _⟩
  · rw [cdf_dirac', ite_eq_right (by linarith)] at h1
    norm_num at h1
  · linarith

/-- With $M = 0$ the choice by the median from the decision takes the gamble, of median $1$
against $9/10$, and the median of the whole return is then $0$ against $9/10$. -/
example :
    cdfQuantile ((11 / 20 : ENNReal) • Measure.dirac (1 : ℝ) +
      (9 / 20 : ENNReal) • Measure.dirac (-(0 + 1))) (1 / 2) = 1 ∧
    cdfQuantile ((4 / 5 : ENNReal) • ((11 / 20 : ENNReal) • Measure.dirac (1 : ℝ) +
      (9 / 20 : ENNReal) • Measure.dirac (-(0 + 1))) +
        (1 / 5 : ENNReal) • Measure.dirac (-0)) (1 / 2) = -0 ∧
    cdfQuantile ((4 / 5 : ENNReal) • Measure.dirac (9 / 10 : ℝ) +
      (1 / 5 : ENNReal) • Measure.dirac (-0)) (1 / 2) = 9 / 10 := by
  obtain ⟨h1, -, h3, h4, -⟩ := medianGreedy_loss 0 le_rfl
  exact ⟨h1, h3, h4⟩

/-- For the point masses at $0$ and $1$, the largest median over all mixtures is $1$. -/
example : IsGreatest ((fun w => cdfQuantile (∑ k, ENNReal.ofReal (w k) •
    ![Measure.dirac (0 : ℝ), Measure.dirac 1] k) (1 / 2)) '' simplex 2) 1 := by
  have : ∀ k, IsProbabilityMeasure (![Measure.dirac (0 : ℝ), Measure.dirac 1] k) := fun k => by
    fin_cases k
    exacts [inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ))),
      inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1 : ℝ)))]
  have h := isGreatest_cdfQuantile_mixture ![Measure.dirac (0 : ℝ), Measure.dirac 1]
    (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : (univ.sup' univ_nonempty fun k => cdfQuantile
      (![Measure.dirac (0 : ℝ), Measure.dirac 1] k) (1 / 2)) = 1 := by
    have hτ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have h0 := cdfQuantile_dirac' 0 hτ
    have h1 := cdfQuantile_dirac' 1 hτ
    refine le_antisymm (sup'_le _ _ fun k _ => ?_) (le_sup'_of_le _ (mem_univ 1) h1.ge)
    fin_cases k
    · exact h0.le.trans zero_le_one
    · exact h1.le
  rwa [e] at h

end CSLibExtTest.Algorithms.Lean.MDP.QuantileGreedy
