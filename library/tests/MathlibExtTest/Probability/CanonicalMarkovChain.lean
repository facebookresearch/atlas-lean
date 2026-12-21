/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CanonicalMarkovChain

/-!
# Tests for the coordinate process of the canonical Markov chain
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open MathlibExt.Probability.MarkovChainConstruction

namespace MathlibExtTest.Probability.CanonicalMarkovChain

/-- The coordinate process of the canonical chain of a two-state kernel is a Markov chain for its
natural filtration. -/
example (μ : Measure Bool) [IsProbabilityMeasure μ] :
    IsMarkovChain (fun n (ω : ℕ → Bool) ↦ ω n) Filtration.piLE
      (Kernel.const Bool (Measure.dirac true)) (markovChainMeasure
        (Kernel.const Bool (Measure.dirac true)) μ) :=
  isMarkovChain_markovChainMeasure _ μ

/-- Combined with the Chapman–Kolmogorov equation: under the identity kernel the canonical chain
never moves, so every `Xₙ` has the initial law. -/
example (μ : Measure Bool) [IsProbabilityMeasure μ] (n : ℕ) :
    (markovChainMeasure Kernel.id μ).map (fun ω ↦ ω n) = μ := by
  have h := (isMarkovChain_markovChainMeasure Kernel.id μ).map_eq_bind_pow 0 n
  rw [zero_add] at h
  have hid : (Kernel.id : Kernel Bool Bool) ^ n = Kernel.id := by
    rw [show (Kernel.id : Kernel Bool Bool) = 1 from rfl, one_pow]
  rw [h, markovChainMeasure_initial_distribution, hid]
  simp only [Kernel.id_apply]
  exact Measure.bind_dirac

/-- Started from the point mass at `true`, the canonical chain is at `true` at time `0` almost
surely. -/
example : ∀ᵐ ω ∂markovChainMeasure (Kernel.id : Kernel Bool Bool) (Measure.dirac true),
    ω 0 = true :=
  ae_eval_zero_markovChainMeasure_dirac _ true

end MathlibExtTest.Probability.CanonicalMarkovChain
