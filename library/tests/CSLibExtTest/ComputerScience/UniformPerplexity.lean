/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PerTokenPerplexity
import CSLibExt.ComputerScience.UniformPerplexity

/-!
# Tests for perplexity of a uniform next-token predictor

This module tests `Cslib.MachineLearning.InformationTheory.perTokenPerplexity_uniform` on
concrete instances: a two-symbol vocabulary scoring a nonempty sentence, and a one-symbol
vocabulary scoring an empty sentence.

## Main results

* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformFinTwo`: uniform distribution on
  `Fin 2`.
* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformPredTwo`: a uniform predictor on
  `Fin 2`.
* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformFinOne`: uniform distribution on
  `Fin 1`.
* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformPredOne`: a uniform predictor on
  `Fin 1`.
* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformPerplexity_fin_two`: perplexity is
  `2` on `Fin 2` with a uniform predictor.
* `CSLibExtTest.ComputerScience.UniformPerplexity.uniformPerplexity_fin_one`: perplexity is
  `1` on `Fin 1` with a uniform predictor.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.UniformPerplexity

open scoped ENNReal BigOperators

/-- Uniform distribution on `Fin 2`, giving `1 / 2` to each element. -/
public noncomputable def uniformFinTwo : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_natCast 2).symm
    have hinv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [h2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      congr 1
      norm_num
    have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    change ∑ _ : Fin 2, (2 : ℝ≥0∞)⁻¹ = 1
    rw [Fin.sum_univ_two, hinv,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), hhalf, ENNReal.ofReal_one])

/-- A next-token predictor on `Fin 2` that is uniform at every history. -/
public noncomputable def uniformPredTwo : List (Fin 2) → PMF (Fin 2) :=
  fun _ => uniformFinTwo

private theorem huniform_two : ∀ (c : List {token : Fin 2 // token ≠ 0}) (w : Fin 2),
    uniformPredTwo (c.map Subtype.val) w =
      (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ := by
  intro c w
  simp [uniformPredTwo, uniformFinTwo, Fintype.card_fin]

/-- Uniform distribution on `Fin 1`, giving `1` to the single element. -/
public noncomputable def uniformFinOne : PMF (Fin 1) :=
  PMF.ofFintype (fun _ => (1 : ℝ≥0∞)) (by
    change ∑ _ : Fin 1, (1 : ℝ≥0∞) = 1
    rw [Fin.sum_univ_one])

/-- A next-token predictor on `Fin 1` that is uniform at every history. -/
public noncomputable def uniformPredOne : List (Fin 1) → PMF (Fin 1) :=
  fun _ => uniformFinOne

private theorem huniform_one : ∀ (c : List {token : Fin 1 // token ≠ 0}) (w : Fin 1),
    uniformPredOne (c.map Subtype.val) w =
      (Fintype.card (Fin 1) : ℝ≥0∞)⁻¹ := by
  intro c w
  simp [uniformPredOne, uniformFinOne]

/-- Perplexity `2` for a uniform predictor on `Fin 2`, on one sentence with one token. -/
public theorem uniformPerplexity_fin_two :
    Cslib.MachineLearning.InformationTheory.perTokenPerplexity uniformPredTwo 0
      (.inr [[⟨1, by decide⟩]]) = some 2 := by
  have h := Cslib.MachineLearning.InformationTheory.perTokenPerplexity_uniform
    uniformPredTwo 0 [[⟨1, by decide⟩]] (by simp) huniform_two
  simpa [Fintype.card_fin] using h

/-- Perplexity `1` for a uniform predictor on `Fin 1`, on one empty sentence. -/
public theorem uniformPerplexity_fin_one :
    Cslib.MachineLearning.InformationTheory.perTokenPerplexity uniformPredOne 0
      (.inr [[]]) = some 1 := by
  have h := Cslib.MachineLearning.InformationTheory.perTokenPerplexity_uniform
    uniformPredOne 0 [[]] (by simp) huniform_one
  simpa [Fintype.card_fin] using h

end CSLibExtTest.ComputerScience.UniformPerplexity

end
