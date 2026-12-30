/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Normal approximation for binomial counts in the moderate-deviation range

Point probabilities and upper tails of a sum of independent Bernoulli variables are compared, in
ratio, with integrals of the normal density. The deviation from the mean may be of larger order
than the standard deviation, so convergence in distribution does not give these limits.

The leading asymptotic of the factorial, which enters the local form, is Mathlib's
`Stirling.factorial_isEquivalent_stirling`.
-/

@[expose] public section

namespace WantedExt.Probability.BinomialModerateDeviationWanted

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- **Normal approximation for binomial counts in the moderate-deviation range.** Let
$0 < p < 1$ and $q = 1 - p$. For each $N$ let $z_N$ be the sum of $N$ independent random variables
on a probability space that may depend on $N$, each equal to $1$ with probability $p$ and to $0$
with probability $q$. Let $B(N) > 0$ for $N \ge 1$, and let $B(N)/N^{2/3} \to 0$; when $p = 1/2$ it
is enough that $B(N)/N^{3/4} \to 0$. As $N \to \infty$:

1. (local form) uniformly over the integers $k$ with $|k - Np| < B(N)$, the ratio of
   $P(z_N = k)$ to
   $\frac{1}{\sqrt{2\pi pqN}} \int_{k-Np-1/2}^{k-Np+1/2} \exp(-\frac{t^2}{2pqN})\,dt$ tends to $1$:
   for every $\varepsilon > 0$ and all large $N$, the ratio is within $\varepsilon$ of $1$ for
   every such $k$. An $N$ for which there is no such $k$ gives no condition;
2. (tail form) for real numbers $u(N)$ with $|u(N) - Np| < B(N)$ for $N \ge 1$, the ratio of
   $P(z_N \ge u(N))$ to
   $\frac{1}{\sqrt{2\pi pqN}} \int_{u(N)-Np}^{\infty} \exp(-\frac{t^2}{2pqN})\,dt$ tends to $1$;
3. (sums of signs) if $\zeta_N$ is the sum of $N$ independent random variables, each equal to $1$
   or $-1$ with probability $1/2$, and $v(N)$ are real numbers with $v(N)/N^{3/4} \to 0$, then the
   ratio of $P(\zeta_N \ge v(N))$ to $Q(v(N)/\sqrt{N})$ tends to $1$, where
   $Q(x) = \frac{1}{\sqrt{2\pi}} \int_x^\infty e^{-t^2/2}\,dt$ is the standard normal upper tail.

Source: R. J. McEliece, E. C. Posner, E. R. Rodemich and S. S. Venkatesh, The capacity of the
Hopfield associative memory, IEEE Trans. Inform. Theory 33 (1987), no. 4, 461–482, Section VII,
Lemmas A, B and B′, (7.1)–(7.3), pp. 470–471, where Lemma B′ is derived from Lemma B with
$p = 1/2$. -/
theorem_wanted binomial_normal_approximation_moderate_deviations :
    (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ B : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < B N) →
      (Tendsto (fun N : ℕ => B N / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) ∨
        (p : ℝ) = 1 / 2 ∧ Tendsto (fun N : ℕ => B N / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0)) →
      ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)] (X : ∀ N, Fin N → Ω N → ℝ),
      (∀ N, iIndepFun (X N) (P N)) →
      (∀ N i, HasLaw (X N i) (bernoulliMeasure 1 0 p) (P N)) →
      let z : ∀ N, Ω N → ℝ := fun N ω => ∑ i, X N i ω
      let σ : ℕ → ℝ := fun N => 2 * p * (1 - p) * N
      (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k : ℤ, |k - N * (p : ℝ)| < B N →
        |(P N).real {ω | z N ω = k} /
            ((√(Real.pi * σ N))⁻¹ *
              ∫ t in (k - N * (p : ℝ) - 1 / 2)..(k - N * (p : ℝ) + 1 / 2),
                Real.exp (-t ^ 2 / σ N)) - 1| < ε) ∧
      ∀ u : ℕ → ℝ, (∀ N, 1 ≤ N → |u N - N * (p : ℝ)| < B N) →
        Tendsto (fun N : ℕ => (P N).real {ω | u N ≤ z N ω} /
          ((√(Real.pi * σ N))⁻¹ *
            ∫ t in Set.Ioi (u N - N * (p : ℝ)), Real.exp (-t ^ 2 / σ N))) atTop (𝓝 1)) ∧
    ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (ξ : ∀ N, Fin N → Ω N → ℝ),
      (∀ N, iIndepFun (ξ N) (P N)) →
      (∀ N i, HasLaw (ξ N i) (bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num, by norm_num⟩) (P N)) →
      let ζ : ∀ N, Ω N → ℝ := fun N ω => ∑ i, ξ N i ω
      let Q : ℝ → ℝ := fun x => (√(2 * Real.pi))⁻¹ * ∫ t in Set.Ioi x, Real.exp (-t ^ 2 / 2)
      ∀ v : ℕ → ℝ, Tendsto (fun N : ℕ => v N / (N : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0) →
        Tendsto (fun N : ℕ => (P N).real {ω | v N ≤ ζ N ω} / Q (v N / √N)) atTop (𝓝 1)

end WantedExt.Probability.BinomialModerateDeviationWanted
