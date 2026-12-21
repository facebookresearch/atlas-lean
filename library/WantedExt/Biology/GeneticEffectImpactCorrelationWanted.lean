/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Biology.GeneticEffectImpactCorrelationWanted

/-- Pearson correlation across the shared SNP indices, sampled uniformly. This is the
centered covariance divided by the product of standard deviations. Division by zero is
totalized to zero, including for constant vectors or an empty index set. -/
noncomputable def snpCorrelation (M : ℕ) (x y : Fin M → ℝ) : ℝ :=
  letI : MeasurableSpace (Fin M) := ⊤
  let μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))
  ProbabilityTheory.covariance x y μ /
    (Real.sqrt (ProbabilityTheory.variance x μ) *
      Real.sqrt (ProbabilityTheory.variance y μ))

/-- Genotype standard deviations, heritabilities, and the two correlations. -/
structure GeneticCorrelations (M : ℕ) where
  sigma₁ : Fin M → ℝ
  sigma₂ : Fin M → ℝ
  heritability₁ : ℝ
  heritability₂ : ℝ
  rhoGE : ℝ
  rhoGI : ℝ

/-- **Genetic-effect and genetic-impact correlation.** For the same `M` SNPs in two
populations, `f₁` and `f₂` are allele frequencies in `[0, 1]`, and `β₁` and `β₂` are
per-allele effects on the same trait. Under Hardy–Weinberg equilibrium, the nonnegative
genotype standard deviations satisfy `σₚᵢ² = 2 fₚᵢ (1 - fₚᵢ)`. The heritability `hₚ²`
is the sum of `σₚᵢ² βₚᵢ²`. Genetic-effect correlation compares the per-allele effects;
genetic-impact correlation compares `σ₁ β₁` and `σ₂ β₂`, the effects on standardized
genotypes. Each squared impact is that SNP's contribution to phenotypic variance.

Effects are sampled uniformly across SNPs for both correlations. The Pearson quotients
use Lean's zero-denominator convention, without imposing nondegeneracy conditions.

Source: B. C. Brown et al., "Transethnic Genetic-Correlation Estimates from Summary
Statistics", Am. J. Hum. Genet. 99 (2016), 76–88, Introduction and Material and Methods,
doi:10.1016/j.ajhg.2016.05.001. -/
public def_wanted geneticCorrelations (M : ℕ) (f₁ f₂ β₁ β₂ : Fin M → ℝ)
    (hf₁ : ∀ i, f₁ i ∈ Set.Icc 0 1) (hf₂ : ∀ i, f₂ i ∈ Set.Icc 0 1) :
    { q : GeneticCorrelations M //
      (∀ i, 0 ≤ q.sigma₁ i ∧ q.sigma₁ i ^ 2 = 2 * f₁ i * (1 - f₁ i)) ∧
      (∀ i, 0 ≤ q.sigma₂ i ∧ q.sigma₂ i ^ 2 = 2 * f₂ i * (1 - f₂ i)) ∧
      q.heritability₁ = ∑ i, q.sigma₁ i ^ 2 * β₁ i ^ 2 ∧
      q.heritability₂ = ∑ i, q.sigma₂ i ^ 2 * β₂ i ^ 2 ∧
      q.rhoGE = snpCorrelation M β₁ β₂ ∧
      q.rhoGI = snpCorrelation M (fun i => q.sigma₁ i * β₁ i)
        (fun i => q.sigma₂ i * β₂ i) ∧
      (∀ i, (q.sigma₁ i * β₁ i) ^ 2 = 2 * f₁ i * (1 - f₁ i) * β₁ i ^ 2) ∧
      (∀ i, (q.sigma₂ i * β₂ i) ^ 2 = 2 * f₂ i * (1 - f₂ i) * β₂ i ^ 2) }

end WantedExt.Biology.GeneticEffectImpactCorrelationWanted
