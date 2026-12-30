/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.CompactBounds

/-!
# Checks for finite populations and the capacity bound
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- One event gives finiteness of the living set for every real time.
example {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) :
    ∀ᵐ ω ∂noiseLaw u, ∀ t, {c | IsAlive a ω t c}.Finite := by
  filter_upwards [ae_regular ha hν hu] with ω h
  exact fun t ↦ (h.births t).subset fun _ hc ↦ ⟨hc.1, hc.2.1⟩

-- At its birth the root already contributes one unit to the envelope.
example {a ν : ℝ} {ω : Noise} (h : Regular a ν ω) : 1 ≤ envelope a ν 0 ω := by
  have ht := h.bound 0 {[]} (by simp [IsBorn, birthTime])
  rw [Finset.sum_singleton] at ht
  exact (one_le_capacity ..).trans ht

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
