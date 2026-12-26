/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.MultisiteHillCoefficient

/-!
# Sharp thresholds for monotonic multisite binding laws

The sharp-threshold theorem for the tilted laws `μ_p` of a positive probability measure `μ` on the
configurations of `N` sites (`Domains.Biology.Biochemistry.MultisiteHillCoefficient.tiltedLaw`),
when every `μ_p` is monotonic and a transitive group of permutations of the sites leaves `μ` and
the increasing event invariant.

## References

* [M. Dougoud, C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems for
  multisite systems*][dougoud2016ultrasensitivity] (not read; unverified)
-/

public section

open MeasureTheory
open scoped NNReal

namespace Domains.Biology.Biochemistry.MultisiteHillCoefficient

/-- **Sharp threshold for monotonic multisite binding laws.** There is a constant $c > 0$ such
that the following holds for every number $N$ of sites, every measure $\mu$ on the configurations
(the sets $n$ of occupied sites, with $|n|$ occupied sites) that is a positive probability measure
($\mu(n) > 0$ for every $n$ and $\sum_n \mu(n) = 1$), and every increasing event $A$ (if $n \in A$
and $n \subseteq m$ then $m \in A$). For $0 < p < 1$ let $\mu_p$ be the tilted law, which gives
$n$ the mass $\mu(n)\, p^{|n|} (1 - p)^{N - |n|} / Z_p$ with
$Z_p = \sum_m \mu(m)\, p^{|m|} (1 - p)^{N - |m|}$. Suppose that every $\mu_p$, $0 < p < 1$, is
monotonic: for every set $J$ of sites, every increasing event that depends only on which sites of
$J$ are occupied has a probability, given the configuration outside $J$, that does not decrease
when that configuration grows (a conditional probability given an event of probability $0$ is
read as $0$). Suppose also that some group $G$ of permutations of the sites acts transitively
(for all sites $i, j$ some $\sigma \in G$ has $\sigma(i) = j$) and leaves both $\mu$ and $A$
invariant, a permutation acting on a configuration by mapping the set of occupied sites. Then for
every $0 < p < 1$ and every site $i$,

$$\frac{d}{dp} \mu_p(A) \ge \frac{c\, \alpha_p}{p\,(1 - p)}\,
\min\{\mu_p(A),\, 1 - \mu_p(A)\}\, \ln N, \qquad
\alpha_p = \mu_p(i \in n)\, \big(1 - \mu_p(i \in n)\big),$$

where $\mu_p(i \in n)$ is the probability that site $i$ is occupied, $\frac{d}{dp}$ is the
derivative of $p \mapsto \mu_p(A)$ (read as $0$ where it is not differentiable) and $\ln 0$ is
read as $0$.

Source: [M. Dougoud, C. Mazza and L. Vinckenbosch, *Ultrasensitivity and sharp threshold theorems
for multisite systems* (Theorem 2 and (16), p. 5; (11), p. 4; (15),
p. 5)][dougoud2016ultrasensitivity] (not read; unverified), stated there for $0 < p < 1$. -/
theorem_wanted sharpThreshold_of_isMonotonicLaw :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (μ : Finset (Fin N) → ℝ≥0) (A : Set (Finset (Fin N))),
      (∀ n, 0 < μ n) → ∑ n, (μ n : ℝ) = 1 → IsUpperSet A →
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, IsMonotonicLaw (tiltedLaw μ p)) →
      (∃ G : Subgroup (Equiv.Perm (Fin N)), (∀ i j, ∃ σ ∈ G, σ i = j) ∧
        (∀ σ ∈ G, ∀ n, μ (n.map σ.toEmbedding) = μ n) ∧
        (∀ σ ∈ G, ∀ n, n.map σ.toEmbedding ∈ A ↔ n ∈ A)) →
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin N,
        c * ((tiltedLaw μ p).real {n | i ∈ n} * (1 - (tiltedLaw μ p).real {n | i ∈ n})) /
              (p * (1 - p)) *
            min ((tiltedLaw μ p).real A) (1 - (tiltedLaw μ p).real A) * Real.log N ≤
          deriv (fun q => (tiltedLaw μ q).real A) p

end Domains.Biology.Biochemistry.MultisiteHillCoefficient
