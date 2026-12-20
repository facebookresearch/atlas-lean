/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Homozygosity of the hierarchical Dirichlet process: the constants of its central limit theorem

For an allele-frequency vector `x = (x₀, x₁, …)`, nonnegative and summing to `1`, and `m ≥ 2`, the
`m`-th order homozygosity is `φ_m(x) = ∑ᵢ xᵢ ^ m` (`homozygosity m x`): the probability that `m`
genes sampled independently from a population with allele frequencies `x` all carry the same
allele.

Feng and Paguyo (2025, Theorem 1.1) give a central limit theorem for the homozygosity
`H_m(α, β) = φ_m(Z)` of the weights `Z` of one group of the hierarchical Dirichlet process with
concentrations `α` (level one) and `β` (level two), as `α, β → ∞` with `α / β → c ∈ (0, ∞)`. Its
constants are written with the unsigned Stirling numbers of the first kind `[m j]`
(`Nat.stirlingFirst m j`, the number of permutations of `m` elements with `j` cycles) and the
Gamma function `Γ`:

* `hdpHomozygosityScale m β r = β ^ (1 - m) ∑_{j=1}^m [m j] Γ(j) r ^ (1 - j)`, Feng–Paguyo's
  `f(β; m, r)`: the theorem centres `H_m(α, β)` at `hdpHomozygosityScale m β (α / β)` and divides
  the difference by `hdpHomozygosityScale m β c`;
* `hdpHomozygosityVariance m c`, the variance `σ_c²` of the limiting normal law.

## References

* S. Feng, J. E. Paguyo, *Central limit theorems associated with the hierarchical Dirichlet
  process*, Stochastic Process. Appl. 190 (2025), 104767, Theorem 1.1 and Remark (d) after it,
  numbered as in arXiv:2404.16034v2.
-/

@[expose] public section

open Finset

namespace Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity

/-- The `m`-th order **homozygosity** `φ_m(x) = ∑ᵢ xᵢ ^ m` of an allele-frequency vector
`x = (x₀, x₁, …)` (indexed from `0`). For `x` nonnegative and summing to `1` and `m ≥ 2`, it is the
probability that `m` genes sampled independently from a population with allele frequencies `x` all
carry the same allele. The sum is a `tsum`, which is `0` when the series is not summable. -/
noncomputable def homozygosity (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑' i, x i ^ m

/-- Feng–Paguyo's scale `f(β; m, r) = β ^ (1 - m) ∑_{j=1}^m [m j] Γ(j) r ^ (1 - j)`, written
`(∑_{j=1}^m [m j] Γ(j) / r ^ (j - 1)) / β ^ (m - 1)`, where `[m j]` is the unsigned Stirling number
of the first kind `Nat.stirlingFirst m j`. In the central limit theorem for the homozygosity of the
hierarchical Dirichlet process (Feng–Paguyo 2025, Theorem 1.1), the centring is
`hdpHomozygosityScale m β (α / β)` and the normalization is `hdpHomozygosityScale m β c`. -/
noncomputable def hdpHomozygosityScale (m : ℕ) (β r : ℝ) : ℝ :=
  (∑ j ∈ Icc 1 m, (Nat.stirlingFirst m j : ℝ) * Real.Gamma j / r ^ (j - 1)) / β ^ (m - 1)

/-- The variance `σ_c²` of the limiting normal law in the central limit theorem for the
homozygosity of the hierarchical Dirichlet process (Feng–Paguyo 2025, Theorem 1.1):
`σ_c² = (∑_{j=1}^{2m} [2m j] Γ(j) / c ^ (j - 1) -
∑_{i, j = 1}^m [m i] [m j] Γ(i + 1) Γ(j + 1) / c ^ (i + j - 1)) /
(∑_{j=1}^m [m j] Γ(j) / c ^ (j - 1)) ^ 2 - m ^ 2`,
where `[m j]` is the unsigned Stirling number of the first kind `Nat.stirlingFirst m j`. -/
noncomputable def hdpHomozygosityVariance (m : ℕ) (c : ℝ) : ℝ :=
  (∑ j ∈ Icc 1 (2 * m), (Nat.stirlingFirst (2 * m) j : ℝ) * Real.Gamma j / c ^ (j - 1) -
      ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 m,
        (Nat.stirlingFirst m i : ℝ) * Nat.stirlingFirst m j *
          (Real.Gamma (i + 1) * Real.Gamma (j + 1)) / c ^ (i + j - 1)) /
    (∑ j ∈ Icc 1 m, (Nat.stirlingFirst m j : ℝ) * Real.Gamma j / c ^ (j - 1)) ^ 2 - (m : ℝ) ^ 2

end Domains.Biology.PopulationGenetics.HierarchicalDirichletHomozygosity
