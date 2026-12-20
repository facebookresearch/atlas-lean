/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PopulationSynchrony
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.UnitInterval

/-! # Tests for the synchrony of a population distribution -/

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

open MathlibExt.MeasureTheory.OptimalTransport.FrechetVariance
open Domains.Biology.PopulationDynamics.PopulationSynchrony

namespace DomainsTest.Biology.PopulationDynamics.PopulationSynchrony

-- A population concentrated in one state of the unit interval is perfectly synchronized.
example (x : I) : synchrony (diracProba x) = 1 :=
  (synchrony_eq_one_iff _).2 ⟨x, rfl⟩

-- Some population on the unit interval is maximally asynchronous, with synchrony zero.
example : ∃ π : ProbabilityMeasure I, synchrony π = 0 := by
  obtain ⟨π, hπ⟩ := exists_frechetVariance_rpow_eq_synchronyNormalizer (M := I)
  exact ⟨π, (synchrony_eq_zero_iff π).2 hπ⟩

-- The unit interval has a positive and finite synchrony normalizer.
example : 0 < synchronyNormalizer I ∧ synchronyNormalizer I < ∞ :=
  ⟨synchronyNormalizer_pos, synchronyNormalizer_lt_top⟩

-- On a one-point state space every population is perfectly synchronized: the normalizer is
-- zero and the quotient by zero is read as zero.
example (π : ProbabilityMeasure Unit) : synchrony π = 1 := by
  refine (synchrony_eq_one_iff π).2 ⟨(), ?_⟩
  refine Subtype.ext (Measure.ext fun s _ => ?_)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [hs.eq_univ]
    exact π.2.measure_univ.trans (diracProba ()).2.measure_univ.symm

-- Synchrony lies in the unit interval even on the real line, where the normalizer is infinite.
example (π : ProbabilityMeasure ℝ) : synchrony π ∈ Icc (0 : ℝ) 1 :=
  synchrony_mem_Icc π

-- Measuring phases on the real line in units twice as large does not change synchrony.
example (π : ProbabilityMeasure ℝ) :
    synchrony (π.map (DilationEquiv.mulLeft (2 : ℝ) two_ne_zero)) = synchrony π :=
  synchrony_map_dilationEquiv _ π

-- Synchrony is a continuous function of the population distribution on the unit interval.
example : Continuous (synchrony : ProbabilityMeasure I → ℝ) :=
  continuous_synchrony

end DomainsTest.Biology.PopulationDynamics.PopulationSynchrony
