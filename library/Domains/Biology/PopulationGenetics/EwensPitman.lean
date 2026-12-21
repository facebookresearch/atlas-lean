/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Ewens
public import MathlibExt.Probability.EwensPitman

/-!
# The Ewens–Pitman urn with `α = 0` is Hoppe's urn

For `α = 0` and `θ > 0`, the transition probabilities
`ProbabilityTheory.EwensPitman.step 0 θ` of the Ewens–Pitman urn on allelic partitions
(`MathlibExt.Probability.EwensPitman`) are those of Hoppe's urn, `hoppeStep θ`
(`Domains.Biology.PopulationGenetics.Ewens`), where `θ = 4Nu` is the scaled mutation rate of the
Ewens sampling formula.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.EwensPitman

open MathlibExt.Biology.PopulationGenetics.Ewens

-- For `α = 0` and `θ > 0` the Ewens–Pitman step is Hoppe's step. At `k = 0` the Ewens–Pitman
-- step starts a block with probability `1`, which is `θ / θ` for `θ ≠ 0`.
theorem step_zero_eq_hoppeStep {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (π : k.Partition)
    (π' : (k + 1).Partition) : ProbabilityTheory.EwensPitman.step 0 θ π π' = hoppeStep θ π π' := by
  unfold ProbabilityTheory.EwensPitman.step hoppeStep
  congr 1
  · split_ifs with h₁ h₂
    · subst h₂
      simp [hθ.ne']
    · simp
    · rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · ring
    · rfl

end Domains.Biology.PopulationGenetics.EwensPitman
