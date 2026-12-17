# Population EASE returns a topological order

Let $G=(V,E)$ be the directed acyclic graph of a [heavy-tailed linear model](../heavy-tailed-linear-scm-causal-tail-asymmetry.md) with $V=\{1,\ldots,p\}$, $p\ge2$. Use the positive edge weights and independent continuous disturbances with comparable regularly varying upper tails and negligible lower tails specified there. Use all $p$ variables. Write $\Gamma_{ji}$ for the population causal tail coefficient from $j$ to $i$.

Every order $\pi$ returned by the [EASE rule](ease-ordering-rule.md) with $C=\Gamma$ is a topological order of $G$: if there is a nonempty directed path in $G$ from $j$ to $i$, then $\pi(j)<\pi(i)$.

## Depends on

- [The greedy EASE ordering rule](ease-ordering-rule.md)
- [Causal tail coefficient and its rank-based estimator](../causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Proof depends on

- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md): for distinct vertices the coefficient is one precisely from an ancestor into its descendant.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §3.1, Proposition 1 and its proof in Appendix B.4; locators checked in [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3).
