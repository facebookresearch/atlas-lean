/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TwoStateRateMLE
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rate of convergence and bounded-edge consistency of the two-state transition-rate MLE

Ho, Dinh, Matsen and Suchard bound the distance between the maximum-likelihood estimate of the
transition rate of the symmetric two-state model and the true rate, with high probability, for
large phylogenetic trees that satisfy two conditions on their shape
(§3, Theorem 1, pp. 7–8), and state that the estimate is consistent on
trees whose branch lengths are bounded above and below (§4, Theorem 2, p. 15). The model, the
likelihood and the two conditions are those of
`Domains.Biology.Phylogenetics.TwoStateRateMLE`.

## References

* L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
  likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
  2019.
-/

/- Reading of the source.

* Taxa are `Fin n`, and a tree is a phylogenetic tree on them (`IsPhylogeny`): every taxon labels
  exactly one leaf, as for the source's trees, whose leaves are labelled by taxon names
  (§2, p. 4). For `μ > 0` and positive branch lengths the leaf states
  have the probabilities `leafProb T μ Y`, which are positive (`leafProb_pos`) and sum to `1`
  (`sum_leafProb`); an event's probability is the sum of the probabilities of its leaf states.
* Branch lengths are positive (`LengthsPos`); the source's `f` is infinite at `0`.
* The source defines `μ̂` as the maximizer of the log-likelihood over `[μlo, μhi]`
  (§3, p. 7); the statements cover every maximizer.
* The source's Theorem 1 gives the probability as `1 - δ` (p. 8), and its
  Lemma 10 holds with probability at least `1 - δ` (p. 13); the statement
  here bounds the probability from below by `1 - δ`.
* Assumption 1 is written for `S_{T,μ}` (Assumption 1, p. 7); the
  statement asks for it at every `μ ∈ [μlo, μhi]`, as the source's Lemma 9 does
  (p. 12).
* In Assumption 2 the constant of `Ω(n)` is positive and fixed for all `n`, as the source defines
  `Ω(n)` (Assumption 2, p. 7); no two of the paths share a node, as in the
  hypothesis of the source's Lemma 5 (p. 9); and the range of the path
  lengths has a positive lower end, as the source's Introduction describes its conditions as
  keeping the distances between leaves from being too small or too large
  (p. 3).
* The constant `C` may depend on every fixed parameter; the source names its dependence on
  `δ, α`, the range of the path lengths and `μlo, μhi` (Theorem 1, p. 7),
  with the constants of the two assumptions fixed beforehand.
* For Theorem 2, consistency is read as convergence in probability along any sequence of trees
  whose numbers of leaves tend to infinity, as the source's Introduction describes consistency as
  the estimate converging to the true value as the traits of more species are observed
  (p. 2), and the edge lengths are bounded below by a positive constant.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.TwoStateRateMLEWanted

open Filter Topology Cslib.Bioinformatics.Phylogenetics
open Domains.Biology.Phylogenetics.TwoStateRateMLE

/-- **Consistency of the transition-rate MLE with a rate.** Let $\underline\mu > 0$ and
$\overline\mu$ be reals, $1 \le \gamma < 2$ and $c_1$ reals, $c_2 > 0$, $\underline d > 0$ and
$\overline d$ reals, $\delta > 0$, and $\alpha$ a real with
$\max\{\log 2 / \log(3/2), \gamma\} < \alpha < 2$. Then there is a constant $C > 0$ with the
following property, for every $n$ and every phylogenetic tree $T$ on the taxa $0, \dots, n - 1$
(a rooted binary tree with branch lengths in which every taxon labels exactly one leaf) whose
branch lengths are positive and which satisfies the two assumptions below.

1. Assumption 1: $S_{T,\mu} < c_1 n^\gamma$ for every $\mu \in [\underline\mu, \overline\mu]$, where
   $S_{T,\mu} = \sum_e f(\mu t_e)^2$ over the branches $e$ of $T$ with lengths $t_e$, and
   $f(x) = \max\{\log 2, \log \frac{1}{1 - e^{-2x}}\}$.
2. Assumption 2: $T$ has more than $c_2 n$ pairs of leaves whose connecting paths are pairwise
   node-disjoint and have lengths (sums of branch lengths) in $[\underline d, \overline d]$.

For $\mu^* \in [\underline\mu, \overline\mu]$, let the leaf states $Y$, a map from the taxa to the
states $\{0, 1\}$, follow the symmetric two-state model on $T$ with rate $\mu^*$: $Y$ has
probability $P_{T,\mu^*}(Y)$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$. Then with probability at least $1 - \delta$, every
maximizer $\hat\mu$ over $[\underline\mu, \overline\mu]$ of the log-likelihood
$\mu \mapsto \ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$ satisfies

$$|\hat\mu - \mu^*| \le C \, \frac{\sqrt{\log n}}{n^{(2 - \alpha)/6}}.$$

Positive branch lengths and $\underline d > 0$ are readings of the source, whose two conditions
keep the edge lengths and the distances between leaves from being too small
(§1, p. 3).

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §3, Theorem 1, pp. 7–8, with Assumptions 1 and 2 and the definitions of $\hat\mu$, $f$ and
$S_{T,\mu}$, p. 7. -/
theorem_wanted mle_consistency_with_rate {μlo μhi γ c₁ c₂ dlo dhi δ α : ℝ}
    (hμlo : 0 < μlo) (hγ₁ : 1 ≤ γ) (hγ₂ : γ < 2) (hc₂ : 0 < c₂) (hdlo : 0 < dlo)
    (hδ : 0 < δ) (hα₁ : max (Real.log 2 / Real.log (3 / 2)) γ < α) (hα₂ : α < 2) :
    ∃ C > 0, ∀ (n : ℕ) (T : BranchLengthTree (Fin n)), IsPhylogeny T → T.LengthsPos →
      (∀ μ ∈ Set.Icc μlo μhi, shortEdgeSum T μ < c₁ * (n : ℝ) ^ γ) →
      HasDisjointLeafPairs T c₂ dlo dhi →
      ∀ μstar ∈ Set.Icc μlo μhi,
        1 - δ ≤ ∑ Y : Fin n → Fin 2,
          {Y : Fin n → Fin 2 | ∀ μhat ∈ Set.Icc μlo μhi,
              IsMaxOn (fun μ => logLik T μ Y) (Set.Icc μlo μhi) μhat →
                |μhat - μstar| ≤
                  C * Real.sqrt (Real.log n) / (n : ℝ) ^ ((2 - α) / 6)}.indicator
            (leafProb T μstar) Y

-- The source proves Theorem 2 by checking Assumptions 1 and 2 (pp. 15–16);
-- it obtains Assumption 1 with `γ = 1` from the lower bound on the edge lengths
-- (p. 15), which needs that bound to be positive.

/-- **Consistency of the transition-rate MLE on trees with bounded branch lengths.** Let
$\underline\mu > 0$, $\overline\mu$, $\underline e > 0$ and $\overline e$ be reals, and for each
$k$ let $T_k$ be a phylogenetic tree on the taxa $0, \dots, n_k - 1$ (a rooted binary tree with
branch lengths in which every taxon labels exactly one leaf) whose branch lengths all lie in
$[\underline e, \overline e]$, where $n_k \to \infty$. Let $\mu^* \in [\underline\mu, \overline\mu]$
and $\varepsilon > 0$, and let the leaf states $Y$ of $T_k$, a map from the taxa to the states
$\{0, 1\}$, follow the symmetric two-state model on $T_k$ with rate $\mu^*$: $Y$ has probability
$P_{T_k,\mu^*}(Y)$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$. Then, as $k \to \infty$, the probability that every
maximizer $\hat\mu$ over $[\underline\mu, \overline\mu]$ of the log-likelihood
$\mu \mapsto \ell_{T_k,\mu}(Y) = \log P_{T_k,\mu}(Y)$ satisfies
$|\hat\mu - \mu^*| \le \varepsilon$ tends to $1$.

The lower bound $\underline e$ is positive, as the source's conditions keep the edge lengths from
being too small (§1, p. 3).

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §4, Theorem 2, p. 15. -/
theorem_wanted mle_consistent_of_bounded_branches {μlo μhi elo ehi ε μstar : ℝ}
    (hμlo : 0 < μlo) (helo : 0 < elo) (hε : 0 < ε) (hμstar : μstar ∈ Set.Icc μlo μhi)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (T : ∀ k, BranchLengthTree (Fin (n k)))
    (hT : ∀ k, IsPhylogeny (T k)) (hlen : ∀ k, ∀ e ∈ branches (T k), elo ≤ e.2 ∧ e.2 ≤ ehi) :
    Tendsto (fun k => ∑ Y : Fin (n k) → Fin 2,
      {Y : Fin (n k) → Fin 2 | ∀ μhat ∈ Set.Icc μlo μhi,
          IsMaxOn (fun μ => logLik (T k) μ Y) (Set.Icc μlo μhi) μhat →
            |μhat - μstar| ≤ ε}.indicator (leafProb (T k) μstar) Y) atTop (𝓝 1)

end WantedExt.Biology.TwoStateRateMLEWanted
