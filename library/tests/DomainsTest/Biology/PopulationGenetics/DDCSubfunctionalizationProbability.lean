/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.DDCSubfunctionalizationProbability

/-!
# Tests for DDC resolution probabilities

At unequal loss and null rates, three subfunctions allow a first resolution by
subfunctionalization at fixation two or three. Check the two joint probabilities that the first
resolution occurs at that fixation and is a subfunctionalization, and the total probabilities of
both outcomes, on a realization of the fixation chain. The two joint probabilities are not the full
law of the first resolution time: nonfunctionalization can already occur at fixation one.
-/

open MeasureTheory WantedExt.Biology.DDCFixationChainWanted
open WantedExt.Biology.DDCSubfunctionalizationProbabilityWanted

-- No fixation index lies between two and one.
example (r b : ℝ) : totalProbability 1 r b = 0 := by
  simp [totalProbability]

-- With two subfunctions only the second fixation can preserve the pair.
example : totalProbability 2 1 2 = 1 / 8 := by
  norm_num [totalProbability, pathProbability, Finset.prod_range_succ]

example : ∃ (M : ℕ) (E : State 3 ≃ Fin (M + 1)) (μ : Measure (ℕ → Fin (M + 1))),
    IsProbabilityMeasure μ ∧ μ.real (resolvedBySubAt 3 M E 2) = 1 / 5 ∧
    μ.real (resolvedBySubAt 3 M E 3) = 1 / 20 ∧
    μ.real (resolvedBySub 3 M E) = 1 / 4 ∧ μ.real (resolvedByNon 3 M E) = 3 / 4 := by
  obtain ⟨M, E, P, μ, ℱ, hμ, hX, hi, hpos, hp, ht⟩ :=
    fixationChain_exists 3 (by decide) 1 2 (by norm_num) (by norm_num)
  obtain ⟨hfirst, hs, hn, _⟩ := subfunctionalization_probability 3 (by decide) 1 2
    (by norm_num) (by norm_num) M E P μ ℱ hμ hX hi hpos hp ht
  have hi23 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  refine ⟨M, E, μ, hμ, ?_⟩
  change (μ (resolvedBySubAt 3 M E 2)).toReal = _ ∧ _
  simp only [measureReal_def, hfirst 2 (by decide) (by decide), hfirst 3 (by decide) (by decide),
    hs, hn, totalProbability, hi23]
  norm_num [pathProbability, Finset.prod_range_succ]
