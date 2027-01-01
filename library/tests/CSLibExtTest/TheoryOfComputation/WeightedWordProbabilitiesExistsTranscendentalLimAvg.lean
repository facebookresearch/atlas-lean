/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.WeightedWordProbabilitiesExistsTranscendentalLimAvg
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for transcendental limiting averages

The witness admits runs almost surely and its word values almost surely avoid each
rational value. Its completed expectation is the same transcendental real.
-/

open Cslib.Automata.WordProbability MeasureTheory

example :
    ∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ c : ℝ, Irrational c ∧
        (∀ᵐ w ∂uniformLetters (Fin (k + 1)),
          Nonempty (A.InfiniteRun w) ∧ A.limAvgValue w = c) ∧
        (∀ r : ℚ, ∀ᵐ w ∂uniformLetters (Fin (k + 1)), A.limAvgValue w ≠ (r : ℝ)) ∧
        signedMean (uniformLetters (Fin (k + 1))).completion A.limAvgValue = c := by
  obtain ⟨k, n, A, hInt, c, htrans, hAE, hmean⟩ := exists_transcendental_limAvg
  refine ⟨k, n, A, hInt, c, htrans.irrational, ?_, ?_, hmean⟩
  · filter_upwards [hAE] with w hw
    refine ⟨Classical.not_not.mp ?_, hw⟩
    rw [← A.limAvgValue_eq_top_iff w, hw]
    exact EReal.coe_ne_top c
  · intro r
    filter_upwards [hAE] with w hw
    rw [hw]
    exact fun h => htrans.irrational ⟨r, EReal.coe_injective h.symm⟩
