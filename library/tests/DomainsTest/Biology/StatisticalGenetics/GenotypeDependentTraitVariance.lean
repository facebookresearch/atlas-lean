/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GenotypeDependentTraitVariance
import Mathlib.Tactic.NormNum

/-!
# Tests for genotype-dependent trait variance from unmodelled interaction

Concrete instances of `condVariance_traitOutcome_eq`: the three genotype variances at
`βE = 0, βGE = 1` and at `βE = 1, βGE = -1`, and the general heteroscedasticity
corollary that the three variances are not all equal when `βGE ≠ 0`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.GenotypeDependentTraitVariance

open MeasureTheory ProbabilityTheory

open WantedExt.Biology.StatisticalGenetics.GenotypeDependentTraitVarianceWanted

-- With `βE = 0` and `βGE = 1`, the three genotype variances are `1`, `2` and `5`.
example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (β₀ βG : ℝ)
    (hG : ∀ ω, G ω = 0 ∨ G ω = 1 ∨ G ω = 2)
    (hGm : Measurable G) (hEm : Measurable E) (hεm : Measurable ε)
    (hE2 : MemLp E 2 μ) (hε2 : MemLp ε 2 μ)
    (hpos : ∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) → μ {ω | G ω = g} ≠ 0)
    (hEG : IndepFun E G μ)
    (hVarE : Var[E; μ] = 1)
    (hε : μ.map ε = gaussianReal 0 1)
    (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ) :
    genotypeVariance μ β₀ βG 0 1 G E ε 0 = 1 ∧
    genotypeVariance μ β₀ βG 0 1 G E ε 1 = 2 ∧
    genotypeVariance μ β₀ βG 0 1 G E ε 2 = 5 := by
  have h1 := (condVariance_traitOutcome_eq μ G E ε β₀ βG 0 1
    hG hGm hEm hεm hE2 hε2 hpos hEG hVarE hε hεindep).1
  have e0 := h1 0 (Or.inl rfl)
  have e1 := h1 1 (Or.inr (Or.inl rfl))
  have e2 := h1 2 (Or.inr (Or.inr rfl))
  norm_num at e0 e1 e2
  exact ⟨e0, e1, e2⟩

-- With `βE = 1` and `βGE = -1`, the variances are `2`, `1`, `2`: the outer genotypes
-- agree while differing from the heterozygote, and the heteroscedasticity disjunction holds.
example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (β₀ βG : ℝ)
    (hG : ∀ ω, G ω = 0 ∨ G ω = 1 ∨ G ω = 2)
    (hGm : Measurable G) (hEm : Measurable E) (hεm : Measurable ε)
    (hE2 : MemLp E 2 μ) (hε2 : MemLp ε 2 μ)
    (hpos : ∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) → μ {ω | G ω = g} ≠ 0)
    (hEG : IndepFun E G μ)
    (hVarE : Var[E; μ] = 1)
    (hε : μ.map ε = gaussianReal 0 1)
    (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ) :
    (genotypeVariance μ β₀ βG 1 (-1) G E ε 0 = 2 ∧
    genotypeVariance μ β₀ βG 1 (-1) G E ε 1 = 1 ∧
    genotypeVariance μ β₀ βG 1 (-1) G E ε 2 = 2) ∧
    (genotypeVariance μ β₀ βG 1 (-1) G E ε 0 ≠
      genotypeVariance μ β₀ βG 1 (-1) G E ε 1 ∨
    genotypeVariance μ β₀ βG 1 (-1) G E ε 1 ≠
      genotypeVariance μ β₀ βG 1 (-1) G E ε 2) := by
  obtain ⟨h1, h2⟩ := condVariance_traitOutcome_eq μ G E ε β₀ βG 1 (-1)
    hG hGm hEm hεm hE2 hε2 hpos hEG hVarE hε hεindep
  have e0 := h1 0 (Or.inl rfl)
  have e1 := h1 1 (Or.inr (Or.inl rfl))
  have e2 := h1 2 (Or.inr (Or.inr rfl))
  norm_num at e0 e1 e2
  exact ⟨⟨e0, e1, e2⟩, h2 (by norm_num)⟩

-- Heteroscedasticity corollary: when `βGE ≠ 0`, the three genotype-specific variances
-- are not all equal.
example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G E ε : Ω → ℝ) (β₀ βG βE βGE : ℝ)
    (hG : ∀ ω, G ω = 0 ∨ G ω = 1 ∨ G ω = 2)
    (hGm : Measurable G) (hEm : Measurable E) (hεm : Measurable ε)
    (hE2 : MemLp E 2 μ) (hε2 : MemLp ε 2 μ)
    (hpos : ∀ g : ℝ, (g = 0 ∨ g = 1 ∨ g = 2) → μ {ω | G ω = g} ≠ 0)
    (hEG : IndepFun E G μ)
    (hVarE : Var[E; μ] = 1)
    (hε : μ.map ε = gaussianReal 0 1)
    (hεindep : IndepFun ε (fun ω => (G ω, E ω)) μ)
    (hβ : βGE ≠ 0) :
    ¬ (genotypeVariance μ β₀ βG βE βGE G E ε 0 =
        genotypeVariance μ β₀ βG βE βGE G E ε 1 ∧
      genotypeVariance μ β₀ βG βE βGE G E ε 1 =
        genotypeVariance μ β₀ βG βE βGE G E ε 2) := by
  have h2 := (condVariance_traitOutcome_eq μ G E ε β₀ βG βE βGE
    hG hGm hEm hεm hE2 hε2 hpos hEG hVarE hε hεindep).2 hβ
  rintro ⟨c01, c12⟩
  exact h2.elim (fun h => h c01) (fun h => h c12)

end DomainsTest.Biology.StatisticalGenetics.GenotypeDependentTraitVariance
