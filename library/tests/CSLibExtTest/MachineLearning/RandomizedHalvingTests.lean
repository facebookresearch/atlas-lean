/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RandomizedHalving

/-!
# Tests for randomized halving

* A class with one concept: no expected mistake on a sequence it labels.
* The bound as an expectation: with independent Bernoulli predictions, the expected number of
  rounds with a wrong prediction is at most `log |C|`.
* Two constant concepts and one example: the output is `1 / 2`, and the bound reads
  `1 / 2 ≤ log 2`.
-/

namespace CSLibExtTest.MachineLearning.RandomizedHalving

open Cslib.MachineLearning.Halving Cslib.MachineLearning.OnlineClassification MeasureTheory
  ProbabilityTheory

variable {X : Type*}

example (c₀ : X → Bool) (S : List (X × Bool)) (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    expectedMistakes (randomizedHalvingPredict {c₀}) S ≤ 0 := by
  simpa using expectedMistakes_randomizedHalvingPredict_le_log {c₀} S (Finset.mem_singleton_self _)
    hcon

example (C : Finset (X → Bool)) (S : List (X × Bool)) {c₀ : X → Bool} (hc₀ : c₀ ∈ C)
    (hcon : ∀ e ∈ S, c₀ e.1 = e.2) :
    ∫ ŷ, (∑ t : Fin S.length, if ŷ t = S[t].2 then (0 : ℝ) else 1)
        ∂Measure.pi (fun t : Fin S.length =>
          Ber(true, false, randomizedHalvingPredict C (S.take t) S[t].1)) ≤
      Real.log C.card := by
  rw [integral_mistakes_eq_expectedMistakes]
  exact expectedMistakes_randomizedHalvingPredict_le_log C S hc₀ hcon

/-- The two constant concepts on `Unit`. -/
def twoConsts : Finset (Unit → Bool) := {fun _ => true, fun _ => false}

theorem card_twoConsts : twoConsts.card = 2 := by
  rw [twoConsts, Finset.card_pair]
  intro h
  simpa using congrFun h ()

example : (randomizedHalvingPredict twoConsts [] () : ℝ) = 1 / 2 := by
  have hvs : versionSpace twoConsts [] = twoConsts := by
    ext c
    simp [versionSpace]
  have hct : countTrue twoConsts [] () = 1 := by
    rw [countTrue, hvs, twoConsts, Finset.filter_insert, Finset.filter_singleton]
    simp
  change (countTrue twoConsts [] () : ℝ) / (versionSpace twoConsts []).card = 1 / 2
  rw [hct, hvs, card_twoConsts]
  norm_num

example : expectedMistakes (randomizedHalvingPredict twoConsts) [((), true)] ≤ Real.log 2 := by
  have h := expectedMistakes_randomizedHalvingPredict_le_log twoConsts [((), true)]
    (c₀ := fun _ => true) (by simp [twoConsts]) (by simp)
  rw [card_twoConsts] at h
  exact_mod_cast h

end CSLibExtTest.MachineLearning.RandomizedHalving
