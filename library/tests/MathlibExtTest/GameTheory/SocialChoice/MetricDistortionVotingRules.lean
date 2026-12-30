/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules
import Mathlib.Tactic.NormNum

/-!
# Tests for Copeland winners, weak majorities and distortion at most three
-/

namespace MathlibExtTest.GameTheory.SocialChoice.MetricDistortionVotingRules

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules
open MathlibExt.GameTheory.SocialChoice (copelandScore winners)

-- In the three-voter cycle `0 ≻ 1 ≻ 2 ≻ 0`, two of the three voters rank `0` above `1`, a weak
-- majority, while only one voter ranks `0` above `2`.
example : 3 ≤ 2 * (supporters condorcetProfile 0 1).card ∧
    ¬ 3 ≤ 2 * (supporters condorcetProfile 0 2).card := by
  rw [condorcet_card01, condorcet_card02]
  norm_num

-- Every Copeland winner of the cycle lies in the uncovered set under weak defeat.
example (w : Fin 3) (hw : w ∈ winners (copelandScore condorcetProfile)) :
    w ∈ weightedUncoveredSet condorcetProfile (1 / 2) :=
  mem_weightedUncoveredSet_half_of_mem_winners_copelandScore hw

-- In the cycle, `0` weakly defeats `1`, so `0` has at most three times the social cost of `1`
-- for every consistent pseudometric.
example (d : PseudoMetric (Fin 3 ⊕ Fin 3) ℝ) (hc : IsConsistent condorcetProfile d) :
    socialCost d 0 ≤ 3 * socialCost d 1 :=
  socialCost_le_three_mul_of_le_two_mul_card_supporters hc (by rw [condorcet_card01]; norm_num)

-- With two candidates, a Copeland winner has the support of at least half of the voters against
-- the other candidate, and every rule choosing Copeland winners has distortion at most `3`.
example {n : ℕ} (σ : Profile (Fin 2) (Fin n)) (hw : (1 : Fin 2) ∈ winners (copelandScore σ)) :
    n ≤ 2 * (supporters σ 1 0).card := by
  simpa using le_two_mul_card_supporters_of_mem_winners_copelandScore_fin_two hw (by decide)

example {n : ℕ} (f : Profile (Fin 2) (Fin n) → Fin 2)
    (hf : ∀ σ, f σ ∈ winners (copelandScore σ)) : distortion f ≤ 3 :=
  distortion_le_three_of_mem_winners_copelandScore_fin_two f hf

end MathlibExtTest.GameTheory.SocialChoice.MetricDistortionVotingRules
