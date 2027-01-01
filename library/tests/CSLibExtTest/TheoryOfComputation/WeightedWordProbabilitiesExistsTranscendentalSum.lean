/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalSum
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Transcendental finite-word values
-/

namespace CSLibExtTest.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalSum

open Cslib.Automata.WordProbability
open scoped ENNReal

local instance instWordMeasurable (n : ℕ) : MeasurableSpace (List (Fin n)) := ⊤

example :
    ∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ r : ℚ, wordCDF (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue r ∈
        Set.Ioo (0 : ℝ≥0∞) 1 := by
  obtain ⟨k, n, A, hA, r, d, hd, hcdf, hnonneg⟩ := exists_transcendental_sum.1
  refine ⟨k, n, A, hA, r, ?_⟩
  have hd0 : d ≠ 0 := fun h => hd (h.symm ▸ isAlgebraic_zero)
  have hd1 : d ≠ 1 := fun h => hd (h.symm ▸ isAlgebraic_one)
  have hle := wordCDF_le_one (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue (r : ℝ)
  rw [hcdf, ← ENNReal.ofReal_one] at hle
  rw [hcdf]
  change 0 < ENNReal.ofReal d ∧ ENNReal.ofReal d < 1
  refine ⟨ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hnonneg hd0.symm), ?_⟩
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact lt_of_le_of_ne ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle) hd1

example :
    ∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ e : ℝ, signedMean (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue = e ∧
        ∀ q : ℚ, e ≠ (q : ℝ) := by
  obtain ⟨k, n, A, hA, e, he, hmean⟩ := exists_transcendental_sum.2
  refine ⟨k, n, A, hA, e, hmean, fun q h => he ?_⟩
  exact h.symm ▸ (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

end CSLibExtTest.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalSum
