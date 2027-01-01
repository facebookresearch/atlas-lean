/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.RandomRankingAUC
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for the AUC of a score that knows nothing

* For $50$ positives and $50$ negatives, the AUC has mean $1/2$ and variance $101/30000$, with a
  standard deviation between $0.058$ and $0.059$.
* For $1$ positive and $1$ negative, the AUC has mean $1/2$ and variance $1/4$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.Statistics.RandomRankingAUC

open ProbabilityTheory MathlibExt.Probability.Statistics.RandomRankingAUC
open scoped BigOperators

/-- For $50$ positives and $50$ negatives, the AUC has mean $1/2$ and variance $101/30000$, with a
standard deviation between $0.058$ and $0.059$. -/
example : 𝔼 σ : Equiv.Perm (Fin (50 + 50)),
      empiricalAUC (fun a => ((σ (Fin.castAdd 50 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 50 b) : ℕ) : ℝ)) = 1 / 2 ∧
    𝔼 σ : Equiv.Perm (Fin (50 + 50)), empiricalAUC (fun a => ((σ (Fin.castAdd 50 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 50 b) : ℕ) : ℝ)) ^ 2 -
      (𝔼 σ : Equiv.Perm (Fin (50 + 50)), empiricalAUC (fun a => ((σ (Fin.castAdd 50 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 50 b) : ℕ) : ℝ))) ^ 2 = 101 / 30000 ∧
    0.058 < √(101 / 30000 : ℝ) ∧ √(101 / 30000 : ℝ) < 0.059 := by
  obtain ⟨h1, h2⟩ := expect_empiricalAUC (m := 50) (n := 50) (by norm_num) (by norm_num)
  refine ⟨h1, by rw [h2]; norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- For $1$ positive and $1$ negative, the AUC has mean $1/2$ and variance $1/4$. -/
example : 𝔼 σ : Equiv.Perm (Fin (1 + 1)),
      empiricalAUC (fun a => ((σ (Fin.castAdd 1 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 1 b) : ℕ) : ℝ)) = 1 / 2 ∧
    𝔼 σ : Equiv.Perm (Fin (1 + 1)), empiricalAUC (fun a => ((σ (Fin.castAdd 1 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 1 b) : ℕ) : ℝ)) ^ 2 -
      (𝔼 σ : Equiv.Perm (Fin (1 + 1)), empiricalAUC (fun a => ((σ (Fin.castAdd 1 a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd 1 b) : ℕ) : ℝ))) ^ 2 = 1 / 4 := by
  obtain ⟨h1, h2⟩ := expect_empiricalAUC (m := 1) (n := 1) le_rfl le_rfl
  refine ⟨h1, by rw [h2]; norm_num⟩

end MathlibExtTest.Probability.Statistics.RandomRankingAUC
