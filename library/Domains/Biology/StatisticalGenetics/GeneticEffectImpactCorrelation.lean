/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Real.Sqrt

/-!
# Genetic-effect and genetic-impact correlation

For $M$ SNPs shared by two populations, with allele frequencies $f_{p i} \in [0, 1]$ and
per-allele effects $\beta_{p i}$ in population $p \in \{1, 2\}$, `geneticCorrelations` gives
the genotype standard deviations under Hardy–Weinberg equilibrium, $\sigma_{p i} \ge 0$ with
$\sigma_{p i}^2 = 2 f_{p i} (1 - f_{p i})$, the heritabilities
$h_p^2 = \sum_i \sigma_{p i}^2 \beta_{p i}^2$, the genetic-effect correlation of $\beta_1$ and
$\beta_2$, and the genetic-impact correlation of $\sigma_1 \beta_1$ and $\sigma_2 \beta_2$. Both
correlations are `snpCorrelation`, the Pearson correlation of two vectors with the SNPs sampled
uniformly, read as $0$ when either vector is constant, as every vector is when $M \le 1$.

## Implementation notes

The standard deviations are the square roots $\sqrt{2 f_{p i} (1 - f_{p i})}$, whose radicands are
nonnegative because each frequency lies in $[0, 1]$.
-/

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
  /-- The genotype standard deviation `σ₁ i` of each SNP `i` in population 1. -/
  sigma₁ : Fin M → ℝ
  /-- The genotype standard deviation `σ₂ i` of each SNP `i` in population 2. -/
  sigma₂ : Fin M → ℝ
  /-- The heritability `h₁²` in population 1. -/
  heritability₁ : ℝ
  /-- The heritability `h₂²` in population 2. -/
  heritability₂ : ℝ
  /-- The genetic-effect correlation. -/
  rhoGE : ℝ
  /-- The genetic-impact correlation. -/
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
public noncomputable def geneticCorrelations (M : ℕ) (f₁ f₂ β₁ β₂ : Fin M → ℝ)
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
      (∀ i, (q.sigma₂ i * β₂ i) ^ 2 = 2 * f₂ i * (1 - f₂ i) * β₂ i ^ 2) } :=
  have hvar : ∀ f : Fin M → ℝ, (∀ i, f i ∈ Set.Icc 0 1) → ∀ i,
      Real.sqrt (2 * f i * (1 - f i)) ^ 2 = 2 * f i * (1 - f i) := fun f hf i =>
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (hf i).1) (sub_nonneg.2 (hf i).2))
  ⟨{ sigma₁ := fun i => Real.sqrt (2 * f₁ i * (1 - f₁ i))
     sigma₂ := fun i => Real.sqrt (2 * f₂ i * (1 - f₂ i))
     heritability₁ := ∑ i, 2 * f₁ i * (1 - f₁ i) * β₁ i ^ 2
     heritability₂ := ∑ i, 2 * f₂ i * (1 - f₂ i) * β₂ i ^ 2
     rhoGE := snpCorrelation M β₁ β₂
     rhoGI := snpCorrelation M (fun i => Real.sqrt (2 * f₁ i * (1 - f₁ i)) * β₁ i)
       (fun i => Real.sqrt (2 * f₂ i * (1 - f₂ i)) * β₂ i) },
    fun i => ⟨Real.sqrt_nonneg _, hvar f₁ hf₁ i⟩,
    fun i => ⟨Real.sqrt_nonneg _, hvar f₂ hf₂ i⟩,
    by simp only [hvar f₁ hf₁],
    by simp only [hvar f₂ hf₂],
    rfl, rfl,
    fun i => by rw [mul_pow, hvar f₁ hf₁],
    fun i => by rw [mul_pow, hvar f₂ hf₂]⟩

end WantedExt.Biology.GeneticEffectImpactCorrelationWanted
