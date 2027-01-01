/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.BackcrossQTLGenotypeProbabilities
import Mathlib.Tactic.NormNum

/-! # Tests for the conditional QTL genotype probabilities in a backcross -/

open MeasureTheory ProbabilityTheory unitInterval
open Domains.Biology.StatisticalGenetics.ExpectedCrossValue
open Domains.Biology.StatisticalGenetics.BackcrossQTL

namespace DomainsTest.Biology.StatisticalGenetics.BackcrossQTLGenotypeProbabilities

-- With `r₁ = r₂ = 1/4`, `r₁₂ = 3/8`. Markers that differ leave the two QTL genotypes equally
-- likely; markers that agree make the matching genotype nine times as likely as the other.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r₁ r₂ α₀ : I}
    (hα₀ : (α₀ : ℝ) = 1 / 2) (h₁ : (r₁ : ℝ) = 1 / 4) (h₂ : (r₂ : ℝ) = 1 / 4)
    {J : Ω → Fin 3 → Fin 2} (hJ : HasLaw J (inheritanceDist ![r₁, r₂] α₀).toMeasure P)
    (hpos : 0 < P {ω | J ω 0 = 0 ∧ J ω 2 = 1}) :
    (P[|{ω | J ω 0 = 0 ∧ J ω 2 = 1}]).real {ω | J ω 1 = 0} = 1 / 2 ∧
      (P[|{ω | J ω 0 = 0 ∧ J ω 2 = 1}]).real {ω | J ω 1 = 1} = 1 / 2 := by
  have h := condProb_qtlGenotype hα₀ (by rw [h₁]; norm_num) (by rw [h₂]; norm_num) hJ 0 1 hpos
  norm_num [h₁, h₂, Prod.ext_iff] at h
  exact h

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r₁ r₂ α₀ : I}
    (hα₀ : (α₀ : ℝ) = 1 / 2) (h₁ : (r₁ : ℝ) = 1 / 4) (h₂ : (r₂ : ℝ) = 1 / 4)
    {J : Ω → Fin 3 → Fin 2} (hJ : HasLaw J (inheritanceDist ![r₁, r₂] α₀).toMeasure P)
    (hpos : 0 < P {ω | J ω 0 = 0 ∧ J ω 2 = 0}) :
    (P[|{ω | J ω 0 = 0 ∧ J ω 2 = 0}]).real {ω | J ω 1 = 0} = 9 / 10 ∧
      (P[|{ω | J ω 0 = 0 ∧ J ω 2 = 0}]).real {ω | J ω 1 = 1} = 1 / 10 := by
  have h := condProb_qtlGenotype hα₀ (by rw [h₁]; norm_num) (by rw [h₂]; norm_num) hJ 0 0 hpos
  norm_num [h₁, h₂, Prod.ext_iff] at h
  exact h

-- The hypotheses are satisfiable: the law itself (`J = id`), with `r₁ = r₂ = 1/4` and a uniform
-- first state, gives the markers `0` and `1` positive probability.
example : 0 < (inheritanceDist ![(⟨1 / 4, by norm_num [unitInterval]⟩ : I),
    ⟨1 / 4, by norm_num [unitInterval]⟩] ⟨1 / 2, by norm_num [unitInterval]⟩).toMeasure
      {j | j 0 = 0 ∧ j 2 = 1} := by
  refine lt_of_lt_of_le ?_ (measure_mono (s := {![0, 0, 1]}) fun j hj => ?_)
  · rw [PMF.toMeasure_apply_singleton _ _ (Set.toFinite _).measurableSet, inheritanceDist_apply,
      Fin.prod_univ_two, ENNReal.ofReal_pos]
    norm_num
  · rw [Set.mem_singleton_iff] at hj
    subst hj
    exact ⟨rfl, rfl⟩

end DomainsTest.Biology.StatisticalGenetics.BackcrossQTLGenotypeProbabilities
