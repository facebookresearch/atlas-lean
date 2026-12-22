/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BayesianMissingInformation

open MeasureTheory
open WantedExt.Biology.BayesianMissingInformationWanted

variable {Ω A S : Type} [MeasurableSpace Ω] [Fintype A] [Fintype S]

-- Under the zero measure the expected missing information vanishes.
example (Θ : Ω → A → S → PMF S) (Φ : A → S → PMF S) :
    expectedMissingInformation (0 : Measure Ω) Θ Φ = 0 := by
  simp [expectedMissingInformation]

-- Under the zero measure the predictive next-state law is the zero measure.
example [MeasurableSpace S] (Θ : Ω → A → S → PMF S) (a : A) (s : S) :
    predictiveNextState (0 : Measure Ω) Θ a s = 0 := by
  simp [predictiveNextState]

section Minimizer

variable {A S : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

-- A point-mass prior on a fixed kernel `θ`, with no observed transitions, meets the hypotheses of
-- `posteriorMean_unique_minimizer`; the Bayesian estimate is then `θ` itself, and no model has
-- smaller expected missing information.
example (θ : A → S → PMF S) :
    ∃ estimate : A → S → PMF S, estimate = θ ∧
      ∀ Φ : A → S → PMF S,
        expectedMissingInformation (Measure.dirac ()) (fun _ => θ) estimate ≤
          expectedMissingInformation (Measure.dirac ()) (fun _ => θ) Φ := by
  obtain ⟨-, estimate, hmean, -, hmin, -⟩ :=
    posteriorMean_unique_minimizer (Measure.dirac ()) (fun _ : Unit => θ) (fun _ => []) []
      (by simp) (by simp) (fun _ _ => measurable_const)
  simp only [Set.ofPred_true, ProbabilityTheory.cond_univ] at hmean hmin
  refine ⟨estimate, ?_, fun Φ => (hmin Φ).1⟩
  funext a s
  ext s'
  have h := hmean a s s'
  rw [integral_const, probReal_univ, one_smul] at h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 h

end Minimizer
