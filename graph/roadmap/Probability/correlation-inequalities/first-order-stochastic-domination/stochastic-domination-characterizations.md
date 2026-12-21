# Characterizations and closure properties of stochastic domination

Let $\mu, \nu$ be probability measures on a preordered measurable space $\alpha$.

1. $\nu \preceq_{\mathrm{st}} \mu$ iff $\int f\,d\nu \le \int f\,d\mu$ for every measurable monotone $f : \alpha \to [0,\infty]$, iff the same holds for every measurable monotone $f : \alpha \to \mathbb{R}$ that is integrable for both $\mu$ and $\nu$.
2. On $\mathbb{N}$: $\nu \preceq_{\mathrm{st}} \mu$ iff $\nu([n, \infty)) \le \mu([n,\infty))$ for all $n$. On $\mathbb{R}$: iff the distribution functions satisfy $F_\mu(x) \le F_\nu(x)$ for all $x$. Mutual domination on $\mathbb{N}$ or $\mathbb{R}$ implies equality.
3. (Closure) Domination is preserved by monotone measurable maps; by mixtures, if $\nu \preceq_{\mathrm{st}} \mu$, the kernels satisfy $\eta(x) \preceq_{\mathrm{st}} \kappa(x)$ pointwise and $\kappa$ is monotone in $x$, then $\nu\eta \preceq_{\mathrm{st}} \mu\kappa$; by independent sums on ordered additive monoids; and $Y \le X$ almost surely under a coupling implies $\mathrm{law}(Y) \preceq_{\mathrm{st}} \mathrm{law}(X)$.

## Proof sketch

For a nonnegative monotone $f$, the layer-cake representation $\int f\,d\nu = \int_0^\infty \nu(\{f > s\})\,ds$ over the upper sets $\{f > s\}$ gives the inequality for nonnegative tests. For an integrable monotone real $f$, apply this to the nonnegative monotone functions $\max(f, -k) + k$; since $\mu$ and $\nu$ have the same total mass $1$, subtracting $k$ gives $\int \max(f,-k)\,d\nu \le \int \max(f,-k)\,d\mu$, and dominated convergence (by $|f|$) as $k \to \infty$ gives item 1. The converse takes $f = \mathbf 1_U$. Upper sets of $\mathbb{N}$ and $\mathbb{R}$ are rays, giving item 2. For mixtures, $\nu\eta(U) = \int \eta(x)(U)\,d\nu \le \int \kappa(x)(U)\,d\nu \le \int \kappa(x)(U)\,d\mu$ since $x \mapsto \kappa(x)(U)$ is monotone; sums are the special case of a translation kernel.

For the coupling implication, take any measurable upper set $U$. Almost surely, $Y \le X$, so $Y \in U$ implies $X \in U$. Thus $\mathbb P(Y \in U) \le \mathbb P(X \in U)$, as required.

## Depends on

- [First-order stochastic domination](first-order-stochastic-domination.md)

## Proof depends on

None.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017. Page numbers refer to [the authors' PDF](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). See §22.2.1 and Lemma 22.5 (pp. 306–307) for tails and couplings on $\mathbb R$, §22.2.2 and the sufficiency proof of Theorem 22.6 (pp. 307–308) for couplings on finite partially ordered sets, and Proposition 22.7 (p. 308) for a single monotone transition kernel.
- The [integral characterization](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/Probability/StochasticDominationCharacterizations.lean#L197-L207) and the [coupling implication](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/Probability/StochasticDominationCharacterizations.lean#L425-L429) on preordered measurable spaces are proved in ATLAS.
- N. Alon and J. H. Spencer, "The Probabilistic Method", Wiley, 4th ed., 2016.
