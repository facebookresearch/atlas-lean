/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.FuzzyKnnSpikeGraphBounds

/-!
# Scale equations on four points of the real line

Each point takes all three other points as neighbours. Exactly one is within the local radius.
-/

namespace DomainsTest.Biology.Neuroscience.FuzzyKnnSpikeGraphBounds

open Filter Topology WantedExt.Biology.FuzzyKnnSpikeGraphWanted

private def wave : Fin 4 → ℝ := ![0, 1, 4, 5]

private def neighbours : Fin 4 → Finset (Fin 4) :=
  ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]

private theorem card_three (i : Fin 4) : (neighbours i).card = 3 := by
  fin_cases i <;> decide

private theorem positive (i : Fin 4) : (posNbrs wave neighbours i).Nonempty := by
  fin_cases i <;> norm_num [posNbrs, neighbours, wave, Real.dist_eq, Finset.filter_insert]

private theorem near_card (i : Fin 4) : ((neighbours i).filter
    (fun j => dist (wave i) (wave j) ≤ localScale wave neighbours i (positive i))).card = 1 := by
  fin_cases i <;>
    norm_num [localScale, posNbrs, neighbours, wave, Real.dist_eq, Finset.filter_insert,
      Finset.filter_singleton, Finset.inf'_insert]

private theorem below_target (i : Fin 4) : (((neighbours i).filter
    (fun j => dist (wave i) (wave j) ≤ localScale wave neighbours i (positive i))).card : ℝ) <
    Real.logb 2 3 := by
  rw [near_card, Nat.cast_one, ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

-- The endpoint limits are different, and the scale equation has a unique positive solution.
example (i : Fin 4) :
    Tendsto (scaleSum wave neighbours i (positive i)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (scaleSum wave neighbours i (positive i)) atTop (𝓝 3) ∧
    scaleSum wave neighbours i (positive i) 1 < scaleSum wave neighbours i (positive i) 2 ∧
    ∃! σ : ℝ, 0 < σ ∧ scaleSum wave neighbours i (positive i) σ = Real.logb 2 3 := by
  obtain ⟨hm, _, hzero, htop, hu, _⟩ :=
    localScale_properties_and_fuzzyGraph_bounds wave neighbours 3 card_three positive below_target
  exact ⟨by simpa only [near_card, Nat.cast_one] using hzero i, htop i,
    hm i (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num), hu i⟩

-- The scales can be chosen simultaneously; both directed weights bound the same edge from below.
example : ∃ σ : Fin 4 → ℝ,
    (∀ i, 0 < σ i ∧ scaleSum wave neighbours i (positive i) (σ i) = Real.logb 2 3) ∧
    ∀ p q, fuzzyGraph wave neighbours positive σ p q ∈ Set.Icc
      (max (dirMatrix wave neighbours positive σ p q) (dirMatrix wave neighbours positive σ q p))
      1 := by
  obtain ⟨_, _, _, _, hu, hbounds⟩ :=
    localScale_properties_and_fuzzyGraph_bounds wave neighbours 3 card_three positive below_target
  choose σ hσ using fun i => (hu i).exists
  obtain ⟨hIcc, hmax⟩ := hbounds σ hσ
  exact ⟨σ, hσ, fun p q => ⟨hmax p q, (hIcc p q).2⟩⟩

end DomainsTest.Biology.Neuroscience.FuzzyKnnSpikeGraphBounds
