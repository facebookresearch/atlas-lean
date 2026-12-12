/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyLikelihoodCounterexample

/-! # Tests for the unbridged triple-repeat counterexample -/

namespace Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen

private def original : List ℕ := [0, 0, 0, 1, 0, 0, 0, 1, 0]
private def observed : List (List ℕ) := [[0, 0, 0, 1], [0, 0, 1, 0]]

-- Both observed words also occur elsewhere; only the specified placements are unbridged.
example : [0, 1].map (fun t => (original.drop t).take 4) = observed := by decide
example : ¬ IsBridged 4 [4, 5] 1 1 ∧ IsBridged 4 [0, 1] 1 1 := by
  unfold IsBridged
  decide +kernel

-- The same observation has positive probability in a second word, but no equal likelihood.
example : [4, 0].map
    (fun t => (([0, 0, 1, 0, 0, 0, 0, 1, 0] : List ℕ).drop t).take 4) = observed := by decide

example : ¬ ∃ w : List ℕ, w.length = 9 ∧ w ≠ original ∧
    readLikelihood 4 w observed = readLikelihood 4 original observed := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hunique⟩ :=
    unbridged_tripleRepeat_likelihood_counterexample
  rintro ⟨w, hlen, hne, h⟩
  exact hne (hunique w hlen h)

end Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
