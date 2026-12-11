/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.Pseudobulk
public import MathlibExt.Probability.Statistics.ANOVA.OneWay

/-!
# Broad-sense heritability from a one-way ANOVA of clonal groups

The untruncated ANOVA estimate of the intraclass correlation from replicate plants of `a`
genotypes, with unequal group sizes.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.AnovaBroadSenseHeritabilityWanted

open ProbabilityTheory (sumSqBetween sumSqWithin)
open MathlibExt.Biology.Omics.Pseudobulk (icc)

/-- **Broad-sense heritability from a one-way ANOVA of clonal groups.** Observe `a ≥ 2`
genotypes `i : Fin a` with fixed group sizes `n i ≥ 2`, and a real measurement `y ⟨i, j⟩` of each
plant `j : Fin (n i)` of genotype `i`; the total size is `N = ∑ i, n i`. Let
`B = sumSqBetween Sigma.fst y / (a - 1)` and `W = sumSqWithin Sigma.fst y / (N - a)` be the
between- and within-genotype mean squares, and `n₀ = (N - (∑ i, n i ^ 2) / N) / (a - 1)`.
When `B + (n₀ - 1) W > 0`, the estimate is `(B - W) / (B + (n₀ - 1) W)`; it is not defined
otherwise. It equals `icc ((B - W) / n₀) W`, the intraclass correlation of the ANOVA estimates
`(B - W) / n₀` and `W` of the genotype and residual variance components, and it is negative
when `B < W`. If all measurements are equal, then `B = W = 0`, so the estimate is not defined.
With equal group sizes `n i = m`, `n₀ = m`. It is read as an estimate of the intraclass
correlation `icc σ_g² σ_e² = σ_g² / (σ_g² + σ_e²)` of a one-way random-intercept model
`Y_ij = μ + G_i + e_ij` with genotype variance `σ_g²` and residual variance `σ_e²`, which is the
population target only when `σ_g² + σ_e² > 0`. With no phenotypic variance there is no variance
fraction to interpret, even though `icc 0 0 = 0` by the convention `x / 0 = 0`. This condition on
the population variances is separate from the condition `B + (n₀ - 1) W > 0` on the sample mean
squares, which defines the estimate. The model is not part of this declaration.

Sources: C. M. Lessells and P. T. Boag, "Unrepeatable repeatabilities: a common mistake",
The Auk 104 (1987), 116–121, https://doi.org/10.2307/4087240. With the mean squares
`MS_A = B` and `MS_W = W`, they define repeatability, the intraclass correlation, as
`r = s_A² / (s² + s_A²)` with `s² = MS_W`, `s_A² = (MS_A - MS_W) / n₀` and `n₀` as above
(Eqs. (2)–(5), p. 116), state that `n₀ = n` for equal group sizes (pp. 116–117) and that `r` is
negative when `MS_A < MS_W` (p. 117), and give `r = (F - 1) / (F - 1 + n₀)` with
`F = MS_A / MS_W` (Eq. (A2.5), p. 121). Read as broad-sense heritability, the between-genotype
component is taken to be genetic. S. R. Searle, "Matrix methods in components of variance and
covariance analysis", Ann. Math. Statist. 27 (1956), 737–748,
https://doi.org/10.1214/aoms/1177728180, §1, Eqs. (1)–(2) (p. 737): the one-way model with
unequal group sizes, the divisors `N - a` and `a - 1`, and the ANOVA estimates `W` and
`(B - W) / n₀`. The sources do not prove the closed form when `W = 0`, nor that equal
measurements give `B = W = 0`. -/
public def_wanted anovaBroadSenseHeritability (a : ℕ) (n : Fin a → ℕ) (ha : 2 ≤ a)
    (hn : ∀ i, 2 ≤ n i) :
    let N : ℝ := ∑ i, (n i : ℝ)
    let B : ((Σ i : Fin a, Fin (n i)) → ℝ) → ℝ := fun y => sumSqBetween Sigma.fst y / (a - 1)
    let W : ((Σ i : Fin a, Fin (n i)) → ℝ) → ℝ := fun y => sumSqWithin Sigma.fst y / (N - a)
    let n₀ : ℝ := (N - (∑ i, (n i : ℝ) ^ 2) / N) / (a - 1)
    { H : (y : (Σ i : Fin a, Fin (n i)) → ℝ) → 0 < B y + (n₀ - 1) * W y → ℝ //
      (∀ y h, H y h = (B y - W y) / (B y + (n₀ - 1) * W y)) ∧
      (∀ y h, H y h = icc ((B y - W y) / n₀) (W y)) ∧
      (∀ y h, B y < W y → H y h < 0) ∧
      (∀ y, (∀ k l, y k = y l) → B y = 0 ∧ W y = 0 ∧ ¬ 0 < B y + (n₀ - 1) * W y) ∧
      ∀ m : ℕ, (∀ i, n i = m) → n₀ = m }

end WantedExt.Biology.StatisticalGenetics.AnovaBroadSenseHeritabilityWanted
