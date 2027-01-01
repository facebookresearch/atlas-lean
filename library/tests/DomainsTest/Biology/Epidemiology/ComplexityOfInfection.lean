/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ComplexityOfInfection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the COIL assay-outcome formulas -/

open Domains.Biology.Epidemiology.ComplexityOfInfection

-- Three lineages: none, all or some carrying the alternate allele.
example : trueOutcome 3 0 = .ref := rfl
example : trueOutcome 3 3 = .alt := rfl
example : trueOutcome 3 1 = .poly := rfl

-- Two lineages at frequency one half: the outcomes have probabilities 1/4, 1/4 and 1/2.
example : outcomeProb (1 / 2) 2 .ref = 1 / 4 := by norm_num [outcomeProb]
example : outcomeProb (1 / 2) 2 .alt = 1 / 4 := by norm_num [outcomeProb]
example : outcomeProb (1 / 2) 2 .poly = 1 / 2 := by norm_num [outcomeProb_poly]

-- The three outcome probabilities sum to one.
example (p : ℝ) (c : ℕ) : ∑ g, outcomeProb p c g = 1 := by
  have huniv : (Finset.univ : Finset Outcome) = {.ref, .alt, .poly} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    outcomeProb_poly]
  simp only [outcomeProb]
  ring

-- With error-free calls, the observed probability is the true one.
example (p : ℝ) (c : ℕ) (h : Outcome) :
    observedOutcomeProb (fun g h => if g = h then 1 else 0) p c h = outcomeProb p c h := by
  simp [observedOutcomeProb]

-- The posterior vanishes outside the candidate range `{1, …, Cmax}`.
example (π : ℕ → ℝ) (E : Outcome → Outcome → ℝ) (p : Fin 2 → ℝ) (S : Finset (Fin 2))
    (h : Fin 2 → Outcome) : coilPosterior π 3 E p S h 0 = 0 := by
  simp [coilPosterior_apply]
