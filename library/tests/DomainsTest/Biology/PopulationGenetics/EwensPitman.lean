/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.EwensPitman

/-! # Tests for the Ewens–Pitman urn with `α = 0` -/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.EwensPitman

open Domains.Biology.PopulationGenetics.EwensPitman
open MathlibExt.Biology.PopulationGenetics.Ewens

-- Through the bridge, the stochasticity of the Ewens–Pitman step gives that of Hoppe's step
-- (`sum_hoppeStep` on `main` proves it directly).
example {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (π : k.Partition) :
    ∑ π' : (k + 1).Partition, hoppeStep θ π π' = 1 := by
  simp_rw [← step_zero_eq_hoppeStep hθ]
  exact ProbabilityTheory.EwensPitman.sum_step zero_lt_one (by simpa using hθ) π

-- From one gene, the second gene copies it with probability `1 / (θ + 1)` in both urns.
example {θ : ℝ} (hθ : 0 < θ) :
    hoppeStep θ (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 2) = 1 / (θ + 1) := by
  rw [← step_zero_eq_hoppeStep hθ]
  simp +decide [ProbabilityTheory.EwensPitman.step]

end DomainsTest.Biology.PopulationGenetics.EwensPitman
