/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PoissonTypeClassification
import MathlibExt.Probability.Percolation.TreePercolation
import Mathlib.Tactic

/-! # Tests for the Poisson-type classification of probability laws on the naturals -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability Set
open WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
open StatMech.Percolation

private abbrev I := Icc (0 : ℝ) 1

-- A regular degree of two: the PGF has a double zero at the origin. The ODE includes
-- this case although its derivative ratio there is 0/0 and hence evaluates to zero.
example : PoissonType (binomial 2 1) 2 (1 / 2) ∧
    ¬ HasConstantDegreeRatio (binomial 2 1) (1 / 2) := by
  have h := (poissonType_characterization (binomial 2 1)).1 2 (1 / 2) (by norm_num) (by norm_num)
  have ode := h.mpr (Or.inl ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl⟩)
  refine ⟨ode, fun ratio => ?_⟩
  have bad := ratio.2.2 0 ⟨le_rfl, zero_le_one⟩
  have zero : pgf id (binomial 2 1) 0 = 0 := by rw [pgf_binomial_eq_treeGF]; norm_num [treeGF]
  rw [zero] at bad
  norm_num at bad

-- The formal exponent would be 3/2, so there is no probability law at all.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (α : ℝ) (hα : 0 < α) :
    ¬ PoissonType ν α (1 / 3) := by
  rintro ode
  rcases ((poissonType_characterization ν).1 α (1 / 3) hα (by norm_num)).mp ode with
    ⟨n, p, _, _, hn, _⟩ | ⟨contra, _⟩ | ⟨r, p, contra, _⟩
  · have e : (2 : ℝ) * n = 3 := by norm_num at hn; linarith
    have en : 2 * n = 3 := by exact_mod_cast e
    omega
  · norm_num at contra
  · norm_num at contra

-- Shape 1/2, mean 1: the canonical failure parameter is 2/3 (not its complement).
-- Both the differential equation and the derivative ratio hold at the endpoints.
example : PoissonType (negBinomialMeasure (1 / 2) 1) 1 3 ∧
    HasConstantDegreeRatio (negBinomialMeasure (1 / 2) 1) 3 := by
  let ν := negBinomialMeasure (1 / 2) 1
  let : IsProbabilityMeasure ν :=
    isProbabilityMeasure_negBinomialMeasure (by norm_num) (by norm_num)
  have spec := poissonType_characterization ν
  have ode : PoissonType ν 1 3 := (spec.1 1 3 (by norm_num) (by norm_num)).mpr <|
    Or.inr (Or.inr ⟨1 / 2, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num [ν]⟩)
  have h₀ : 0 < pgf id ν 0 := by
    rw [pgf_zero id ν measurable_id]
    change 0 < (negBinomialMeasure (1 / 2) 1).real {0}
    rw [negBinomialMeasure_real_singleton (by norm_num) (by norm_num)]
    simp [negBinomialReal]; positivity
  have z : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h₁ := (ode 0 z).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 z)
  exact ⟨ode, (spec.2.2 h₀ (by rw [h₁]; positivity) 3 (by norm_num)).mp ⟨1, by norm_num, ode⟩⟩

-- At κ = 0 the Bernoulli PGF is affine even at zero; it has the prescribed slope.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] (h : PoissonType ν (3 / 5) 0) :
    pgf id ν (1 / 4) = 11 / 20 := by
  obtain ⟨_, _, _, line⟩ := (poissonType_characterization ν).2.1 (3 / 5) (by norm_num) h
  rw [line _ ⟨by norm_num, by norm_num⟩]; norm_num
