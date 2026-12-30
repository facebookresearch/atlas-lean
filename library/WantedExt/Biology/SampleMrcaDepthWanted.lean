/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SampleMrcaDepth
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.RingTheory.Binomial

/-!
# Sample MRCA depth under beta splitting

The target covers the probability of a common ancestor at the root and the three
fixed-sample limit laws for the depth of the most recent common ancestor.
-/

public section

namespace Biology.Phylogenetics.SampleMrca

open Filter MeasureTheory ProbabilityTheory Topology

/-- **Depth of the most recent common ancestor of sampled tips.**
For real $β > -2$, a clade of $n$ labelled leaves splits recursively into children of sizes
$i,n-i$ with probabilities proportional to $Γ(i+β+1)Γ(n-i+β+1)/(i!(n-i)!)$ for $1 ≤ i < n$.
For a uniform sample of $2 ≤ k ≤ n$ leaves without replacement, let $D_{n,k}$ be the depth
in edges of their most recent common ancestor, with masses `depthMass β k n`.
Write $H_j$ for the $j$th harmonic number and use falling factorials divided by $j!$ for
$\binom{x}{j}$ with real $x$. Fuchs and Steel give the following laws:

* At $β=-1$ the root probability is $H_{k-1}/H_{n-1}$. It tends to zero at fixed $k$ and to
  $α$ if $k \sim n^α$ with $0 < α ≤ 1$. For $β \ne -1$ the root probability is

  $$1-\frac{2\prod_{j=1}^k(β+j)}{k!\binom nk}
  \frac{\binom{n+2β+1}{n-k}-\binom{n+β}{n-k}}{\binom{n+2β+1}n-2\binom{n+β}n}.$$

* For fixed $k ≥ 2$ and $β > -1$ (including Yule–Harding, $β=0$), the limiting mass at
  $r ≥ 0$ is $(1-q)q^r$, where
  $q=\prod_{j=2}^k (β+j)/(2β+j+1)=2Γ(2β+2)Γ(β+k+1)/(Γ(β+1)Γ(2β+k+2))$.
* At criticality $β=-1$ and fixed $k ≥ 2$, $H_{k-1}D_{n,k}/\log n$ converges in law to
  the rate-one exponential distribution.
* In the uniform (PDA) case $β=-3/2$ and for fixed $k ≥ 2$, $D_{n,k}/\sqrt n$ converges in
  law to the unique probability law with moments
  $m! C_{k-1} k! \sqrt{π}/(4^{k-1} Γ(k+(m-1)/2))$ for $m ≥ 0$, with $C_j$ Catalan.

The laws for $n < k$ are arbitrary and do not affect these limits.

Source: [M. Fuchs and M. Steel, *Predicting the depth of the most recent common ancestor of a
random sample of k species: the impact of phylogenetic tree shape* (Theorems 1, 2, 9 and 12,
Corollaries 5 and 6 and Proposition 14)][fuchs2026depth] (not read; unverified). -/
public theorem_wanted sampleMrcaDepth (β : ℝ) (hβ : -2 < β) :
    (∀ n k : ℕ, 2 ≤ k → k ≤ n →
      depthMass β k n 0 = if β = -1 then (harmonic (k - 1) : ℝ) / harmonic (n - 1)
      else 1 - 2 * (∏ j ∈ Finset.Icc 1 k, (β + j)) / ((k.factorial : ℝ) * n.choose k) *
        ((Ring.choose (n + 2 * β + 1) (n - k) - Ring.choose (n + β) (n - k)) /
          (Ring.choose (n + 2 * β + 1) n - 2 * Ring.choose (n + β) n))) ∧
    (β = -1 → ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ K : ℕ → ℕ,
      (∀ᶠ n in atTop, 2 ≤ K n ∧ K n ≤ n) →
      Tendsto (fun n => (K n : ℝ) / (n : ℝ) ^ α) atTop (𝓝 1) →
      Tendsto (fun n => depthMass β (K n) n 0) atTop (𝓝 α)) ∧
    ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ → ProbabilityMeasure ℕ,
      (∀ n : ℕ, k ≤ n → ∀ r : ℕ, (D n : Measure ℕ).real {r} = depthMass β k n r) ∧
      (-1 < β →
        let q := ∏ j ∈ Finset.Icc 2 k, (β + j) / (2 * β + j + 1)
        q = 2 * Real.Gamma (2 * β + 2) * Real.Gamma (β + k + 1) /
            (Real.Gamma (β + 1) * Real.Gamma (2 * β + k + 2)) ∧
          ∃ G : ProbabilityMeasure ℕ,
            (∀ r : ℕ, (G : Measure ℕ).real {r} = (1 - q) * q ^ r) ∧ Tendsto D atTop (𝓝 G)) ∧
      (β = -1 →
        letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        Tendsto (fun n => depthMass β k n 0) atTop (𝓝 0) ∧
          TendstoInDistribution (fun (n r : ℕ) => (harmonic (k - 1) : ℝ) * r / Real.log n)
            atTop id (fun n => (D n : Measure ℕ)) (expMeasure 1)) ∧
      (β = -3 / 2 →
        let moments (μ : ProbabilityMeasure ℝ) := ∀ m : ℕ,
          Integrable (fun x : ℝ => x ^ m) (μ : Measure ℝ) ∧
          ∫ x, x ^ m ∂(μ : Measure ℝ) =
            (m.factorial : ℝ) * catalan (k - 1) * k.factorial * Real.sqrt Real.pi /
              (4 ^ (k - 1) * Real.Gamma (k + ((m : ℝ) - 1) / 2))
        ∃ μ : ProbabilityMeasure ℝ, moments μ ∧ (∀ ν, moments ν → ν = μ) ∧
          TendstoInDistribution (fun (n r : ℕ) => (r : ℝ) / Real.sqrt n)
            atTop id (fun n => (D n : Measure ℕ)) (μ : Measure ℝ))

end Biology.Phylogenetics.SampleMrca
