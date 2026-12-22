/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.SmallRestrictionSwitching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Switching lemma for small restrictions

If a random restriction satisfies every `i`-DNF of large covering number with high probability,
then after the restriction every `k`-DNF is strongly represented by a short decision tree with
high probability. This file states the switching lemma for small restrictions of Segerlind, Buss
and Impagliazzo, its normal form, and its instance for the distribution `𝒟_p` that leaves each
of `n` variables unset with probability `1 - p` and sets it to `0` or `1` with probability
`p / 2` each.

The DNFs are those of `Cslib.Logic.LegacyPL.ResK`, over a finite set of variables (`DNF.vars`),
and none of their terms contains a literal together with its negation (`DNF.TermsConsistent`):
the source specifies the constant `0` by such a set of literals, so its terms of this form are not
conjunctions of literals. Probabilities are outer measures of probability mass functions on
restrictions `ℕ → Option Bool`, as real numbers.

## References

* Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
  Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
  doi:10.1137/S0097539703428555 (Theorem 3.3, Corollary 3.4, Corollary 3.7).
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.ResK

/-- **Switching lemma for small restrictions.** Let $V$ be a finite set of variables; below, a
DNF has its variables in $V$ and none of its terms contains a literal together with its
negation. Let $k \ge 1$, let $s_0, \dots, s_{k-1}$ and $p_1, \dots, p_k$ be positive reals, and
let $\mathcal D$ be a probability distribution on restrictions $\rho : \mathbb{N} \to
\{0, 1, \ast\}$ such that for every $i$ with $1 \le i \le k$ and every $i$-DNF $G$ with
$c(G) > s_{i-1}$, $\Pr_{\rho \sim \mathcal D}[G{\upharpoonright_\rho} \ne 1] \le p_i$. Then for
every $k$-DNF $F$,
$$\Pr_{\rho \sim \mathcal D}\Bigl[h(F{\upharpoonright_\rho}) > \sum_{i=0}^{k-1} s_i\Bigr] \le
\sum_{i=1}^{k} 2^{\sum_{j=i}^{k-1} s_j}\, p_i .$$
Here $G{\upharpoonright_\rho}$ is the restriction of the DNF $G$ by $\rho$, and
$G{\upharpoonright_\rho} = 1$ means that it is the DNF $\{\emptyset\}$ whose only term is
empty; $c$ is the covering number (which is $0$ for a DNF containing the empty term) and $h$
the representation height, both as defined for DNFs of this kind; a probability is the outer
measure of the probability mass function $\mathcal D$ as a real number, and $s$ and $p$ are
real sequences indexed by $\mathbb{N}$ of which only $s_0, \dots, s_{k-1}$ and $p_1, \dots, p_k$
enter the statement.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Theorem 3.3; read in the SIAM version posted on Sam Buss's web
page). -/
public theorem_wanted switching_lemma (V : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (s p : ℕ → ℝ)
    (hs : ∀ i < k, 0 < s i) (hp : ∀ i ∈ Finset.Icc 1 k, 0 < p i)
    (𝒟 : PMF (ℕ → Option Bool))
    (h𝒟 : ∀ i ∈ Finset.Icc 1 k, ∀ G : DNF, G.vars ⊆ V → G.TermsConsistent → G.WidthLE i →
      s (i - 1) < G.coveringNumber →
        (𝒟.toOuterMeasure {ρ | G.restrict ρ ≠ {∅}}).toReal ≤ p i)
    (F : DNF) (hFV : F.vars ⊆ V) (hFc : F.TermsConsistent) (hF : F.WidthLE k) :
    (𝒟.toOuterMeasure
        {ρ | (∑ i ∈ Finset.range k, s i) < (F.restrict ρ).representationHeight}).toReal ≤
      ∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ (∑ j ∈ Finset.Ico i k, s j) * p i

/-- **Switching lemma for small restrictions, normal form.** Let $V$ be a finite set of
variables; below, a DNF has its variables in $V$ and none of its terms contains a literal
together with its negation. Let $k$, $s$ and $d$ be positive integers, let
$\gamma, \delta \in (0, 1]$, and let $\mathcal D$ be a probability distribution on restrictions
$\rho : \mathbb{N} \to \{0, 1, \ast\}$ such that
$\Pr_{\rho \sim \mathcal D}[G{\upharpoonright_\rho} \ne 1] \le d\, 2^{-\delta\, c(G)^{\gamma}}$
for every $k$-DNF $G$. Then for every $k$-DNF $F$,
$$\Pr_{\rho \sim \mathcal D}\bigl[h(F{\upharpoonright_\rho}) > 2s\bigr] \le
d\, k\, 2^{-\delta' s^{\gamma'}}, \qquad \delta' = 2 (\delta / 4)^k, \quad \gamma' = \gamma^k .$$
The conventions are those of the switching lemma for small restrictions, and a power $a^x$ with
$a \ge 0$ and a real exponent $x$ is the real power, with $0^x = 0$ for $x \ne 0$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Corollary 3.4; read in the SIAM version posted on Sam Buss's web
page). -/
public theorem_wanted switching_lemma_normal_form (V : Finset ℕ) (k s d : ℕ) (hk : 0 < k)
    (hs : 0 < s) (hd : 0 < d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (𝒟 : PMF (ℕ → Option Bool))
    (h𝒟 : ∀ G : DNF, G.vars ⊆ V → G.TermsConsistent → G.WidthLE k →
      (𝒟.toOuterMeasure {ρ | G.restrict ρ ≠ {∅}}).toReal ≤
        d * (2 : ℝ) ^ (-(δ * (G.coveringNumber : ℝ) ^ γ)))
    (F : DNF) (hFV : F.vars ⊆ V) (hFc : F.TermsConsistent) (hF : F.WidthLE k) :
    (𝒟.toOuterMeasure {ρ | 2 * s < (F.restrict ρ).representationHeight}).toReal ≤
      d * k * (2 : ℝ) ^ (-(2 * (δ / 4) ^ k * (s : ℝ) ^ (γ ^ k)))

/-- **Switching lemma for uniform small restrictions.** For every $k \ge 1$ there is
$\gamma > 0$ such that for every $n \in \mathbb{N}$, every $k$-DNF $F$ whose variables are among
$x_0, \dots, x_{n-1}$ and none of whose terms contains a literal together with its negation,
every $w > 0$ and every $p \in [0, 1]$ with $p \ge n^{-1/(2k^2)}$,
$$\Pr_{\rho \sim \mathcal D_p}\bigl[h(F{\upharpoonright_\rho}) > w\bigr] \le
k\, 2^{-\gamma w n^{-1/2}} ,$$
where $\mathcal D_p$ is the distribution on restrictions that leaves each of the $n$ variables
unset with probability $1 - p$ and sets it to $0$ or to $1$ with probability $p / 2$ each,
independently, and leaves every other variable unset. The constant $\gamma$ depends only on
$k$. The conventions are those of the switching lemma for small restrictions, and a power $a^x$
with $a \ge 0$ and a real exponent $x$ is the real power, with $0^x = 0$ for $x \ne 0$, so for
$n = 0$ both $n^{-1/(2k^2)}$ and $n^{-1/2}$ are $0$.

Source: Nathan Segerlind, Samuel R. Buss, Russell Impagliazzo, "A Switching Lemma for Small
Restrictions and Lower Bounds for k-DNF Resolution", *SIAM Journal on Computing*, 2004,
doi:10.1137/S0097539703428555 (Corollary 3.7; read in the SIAM version posted on Sam Buss's web
page). -/
public theorem_wanted switching_lemma_randomRestriction (k : ℕ) (hk : 1 ≤ k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) (F : DNF), F.vars ⊆ Finset.range n → F.TermsConsistent →
      F.WidthLE k → ∀ w : ℝ, 0 < w → ∀ p : unitInterval,
        (n : ℝ) ^ (-1 / (2 * (k : ℝ) ^ 2)) ≤ (p : ℝ) →
          ((randomRestriction n p).toOuterMeasure
              {ρ | w < (F.restrict ρ).representationHeight}).toReal ≤
            k * (2 : ℝ) ^ (-(γ * w * (n : ℝ) ^ (-1 / 2 : ℝ)))

end Cslib.Logic.LegacyPL.ResK
