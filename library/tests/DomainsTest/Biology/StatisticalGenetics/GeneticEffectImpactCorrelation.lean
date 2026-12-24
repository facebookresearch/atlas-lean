/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GeneticEffectImpactCorrelation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the genetic-effect and genetic-impact correlations

With one SNP at allele frequency one half in both populations and unit per-allele effects, the
squared genotype standard deviation and the heritability of the first population are one half.
The last example checks that this frequency lies in $[0, 1]$.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.GeneticEffectImpactCorrelation

open WantedExt.Biology.GeneticEffectImpactCorrelationWanted

example (h : ∀ i : Fin 1, (![1 / 2] : Fin 1 → ℝ) i ∈ Set.Icc 0 1) :
    (geneticCorrelations 1 ![1 / 2] ![1 / 2] ![1] ![1] h h).1.sigma₁ 0 ^ 2 = 1 / 2 := by
  rw [((geneticCorrelations 1 ![1 / 2] ![1 / 2] ![1] ![1] h h).2.1 0).2]
  norm_num

example (h : ∀ i : Fin 1, (![1 / 2] : Fin 1 → ℝ) i ∈ Set.Icc 0 1) :
    (geneticCorrelations 1 ![1 / 2] ![1 / 2] ![1] ![1] h h).1.heritability₁ = 1 / 2 := by
  simp [geneticCorrelations]
  norm_num

example : ∀ i : Fin 1, (![1 / 2] : Fin 1 → ℝ) i ∈ Set.Icc 0 1 := by
  intro i
  fin_cases i
  norm_num

end DomainsTest.Biology.StatisticalGenetics.GeneticEffectImpactCorrelation
