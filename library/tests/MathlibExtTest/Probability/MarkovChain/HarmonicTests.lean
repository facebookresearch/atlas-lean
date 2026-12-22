/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.HarmonicTests

/-! # Tests of the harmonic and superharmonic criteria -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {X : ℕ → Ω → Bool}

private def payoff (b : Bool) : ℝ := if b then 1 else 0

private lemma payoff_bdd : ∃ C, ∀ b, ‖payoff b‖ ≤ C := by
  exact ⟨1, fun b ↦ by cases b <;> simp [payoff]⟩

-- The identity transition preserves both payoffs pointwise.
example (hX : IsMarkovChain X ℱ Kernel.id μ) : Martingale (fun n ↦ payoff ∘ X n) ℱ μ := by
  apply (hX.harmonic_and_superharmonic_tests (measurable_of_finite payoff) payoff_bdd).1
  intro x; rw [Kernel.id_apply, integral_dirac]
-- This kernel sends both states to the zero-payoff state. The inequality is strict at true.
example (hX : IsMarkovChain X ℱ (Kernel.const Bool (Measure.dirac false)) μ) :
    Supermartingale (fun n ↦ payoff ∘ X n) ℱ μ := by
  apply (hX.harmonic_and_superharmonic_tests (measurable_of_finite payoff) payoff_bdd).2
  intro x; cases x <;> simp [payoff]
