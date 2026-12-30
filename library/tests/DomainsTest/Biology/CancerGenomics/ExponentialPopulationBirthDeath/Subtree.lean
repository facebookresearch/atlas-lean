/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Subtree

/-!
# Tests for the noise and descendants of a potential child
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

-- Two successive subtree restrictions preserve the youngest-first order.
example (ω : Noise) (c d : Individual) :
    subtree d (subtree c ω) = subtree (d ++ c) ω := by
  funext e
  simp [subtree, List.append_assoc]

-- A split at time L starts the second child's clone at relative time zero.
example (a : ℝ) (ω : Noise) (h : offspring ω [] = 2) :
    cloneSize a ω (lifetime a ω []) [1] = popSize a (subtree [1] ω) 0 := by
  have hb : IsBorn ω [1] := by simp [IsBorn, h]
  rw [cloneSize_eq_popSize hb]
  simp [birthTime]

-- Restricting the parent coordinate does not bias events in the potential child trees.
example (u : PMF ℕ) (A : Set IndividualNoise) (B C : Set Noise)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    noiseLaw u {ω | ω [] ∈ A ∧ subtree [0] ω ∈ B ∧ subtree [1] ω ∈ C} =
      individualLaw u A * (noiseLaw u B * noiseLaw u C) := by
  have h := measurePreserving_root_children u
  have he := Measure.map_apply (μ := noiseLaw u) h.measurable (ha.prod (hb.prod hc))
  rw [h.map_eq, Measure.prod_prod, Measure.prod_prod] at he
  exact he.symm

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
