/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.AdaptiveAdversary

/-!
# Tests for adaptive adversaries

Against the standard optimal algorithm for the maps from a one-point set to three labels, of
Littlestone dimension $1$, every adaptive adversary whose play the class realizes causes at most
one mistake. The example assumes that the class realizes the play.
-/

@[expose] public section

open Cslib.MachineLearning.Littlestone Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.AdaptiveAdversary

/-- All maps from a one-point set to three labels. -/
def allMaps : ConceptClass Unit (Fin 3) := Set.univ

/-- For the maps from a one-point set to three labels, an adaptive adversary whose play the class
realizes causes the standard optimal algorithm at most one mistake. -/
example (adv : List (Fin 3) → Unit × Fin 3) (T : ℕ)
    (h : (versionSpace allMaps
      (playExamples (adversaryPlay (standardOptimal allMaps) adv T))).Nonempty) :
    (playMistakes (adversaryPlay (standardOptimal allMaps) adv T) : ℕ∞) ≤ 1 := by
  refine (playMistakes_le_iSup _ adv T h).trans ?_
  rw [iSup_mistakes_standardOptimal, optimalMistakeBound_eq]
  refine (multiclassLittlestoneDimension_le_iff (n := 1)).2 fun h2 => ?_
  obtain ⟨r, y₀, y₁, -, h₀, -⟩ := hasMistakeTree_succ_iff.1 h2
  obtain ⟨r', z₀, z₁, hz, h₀₀, h₀₁⟩ := hasMistakeTree_succ_iff.1 h₀
  obtain ⟨c, ⟨⟨-, hc⟩, hc'⟩⟩ := hasMistakeTree_zero_iff.1 h₀₀
  obtain ⟨d, ⟨⟨-, hd⟩, hd'⟩⟩ := hasMistakeTree_zero_iff.1 h₀₁
  exact hz (hc'.symm.trans (hc.trans (hd.symm.trans hd')))

end CSLibExtTest.MachineLearning.AdaptiveAdversary
