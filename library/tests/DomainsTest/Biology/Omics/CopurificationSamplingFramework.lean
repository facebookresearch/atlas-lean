/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CopurificationSamplingFramework

/-!
# Tests for the sampling framework

The coordinates of the product law `trialLaw` satisfy the hypotheses of the theorem, for every
matrix of counts; and the Poisson score is evaluated at a small set of counts.
-/

open Domains.Biology.Omics.CopurificationSampling MeasureTheory ProbabilityTheory Filter
open scoped unitInterval Topology

private theorem entry_hasLaw {R E : Type*} [Fintype R] [Fintype E] (p : I) (counts : R × E → ℕ)
    (t : ℕ) (c : R × E) : HasLaw (fun B : ℕ → BinaryMatrix R E => B t c)
      (bernoulliMeasure true false (observationProb p (counts c))) (trialLaw p counts) :=
  (cell_hasLaw p counts c).comp (trial_hasLaw p counts t)

private theorem entries_independent {R E : Type*} [Fintype R] [Fintype E] (p : I)
    (counts : R × E → ℕ) (t : ℕ) :
    iIndepFun (fun c (B : ℕ → BinaryMatrix R E) => B t c) (trialLaw p counts) :=
  (iIndepFun_iff_hasLaw_pi_pi (entry_hasLaw p counts t)).2 (trial_hasLaw p counts t)

/-- The hypotheses can be met: independent draws from `matrixLaw` exist for all counts. -/
theorem ae_tendsto_of_trialLaw {R E P : Type*} [Fintype R] [Fintype E] {p : I}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (counts : R × E → ℕ)
    (S : P → P → BinaryMatrix R E → ℝ) (a b : P) :
    ∀ᵐ B ∂trialLaw p counts, Tendsto (ensembleScore (S a b) B) atTop
      (𝓝 (∫ M, S a b M ∂matrixLaw p counts)) := by
  have h := sampling_framework hp hp' counts (fun t (B : ℕ → BinaryMatrix R E) => B t)
    (entry_hasLaw p counts) (entries_independent p counts) (trials_independent p counts) S
  filter_upwards [h.2.2.1 a b] with B hB
  exact hB

/-- With one co-purifying pair in all, involving both proteins, and no experiment counted for
them, the mean is `1` and the score is `-log (1 - exp (-1))`. -/
example : Hart.poissonScore 0 1 1 1 = some (-Real.log (1 - Real.exp (-1))) := by
  let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let counts : Unit × Unit → ℕ := fun _ => 0
  have h := sampling_framework (p := p) (by norm_num [p]) (by norm_num [p]) counts
    (fun t (B : ℕ → BinaryMatrix Unit Unit) => B t) (entry_hasLaw p counts)
    (entries_independent p counts) (trials_independent p counts) (fun (_ _ : Unit) _ => 0)
  have h' := h.2.2.2 0 1 1 1 one_pos one_pos one_pos
  simpa [poissonCDF] using h'
