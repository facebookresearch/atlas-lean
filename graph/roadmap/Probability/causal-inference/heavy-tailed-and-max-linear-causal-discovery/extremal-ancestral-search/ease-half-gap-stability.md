# EASE stability under a half-gap perturbation

Use all $p\ge2$ variables of a [heavy-tailed linear model](../heavy-tailed-linear-scm-causal-tail-asymmetry.md) on a finite directed acyclic graph $G=(V,E)$ with the assumptions of the population theorem. Let $\Gamma_{ji}$ be the population causal tail coefficient from $j$ to $i$. Let $\operatorname{An}(i,G)$ consist of $i$ and every vertex with a nonempty directed path to it. Set

$$
\eta=\max\{\Gamma_{ji}:i\in V,\ j\in V\setminus\operatorname{An}(i,G)\}<1,
\qquad
\delta=\frac{1-\eta}{2}.
$$

The maximum is over a nonempty set because $p\ge2$ and $G$ is acyclic. For any real estimated matrix $\widehat\Gamma$, if $\max_{j\ne i}|\widehat\Gamma_{ji}-\Gamma_{ji}|<\delta$, every [EASE order](ease-ordering-rule.md) computed from $\widehat\Gamma$ is topological. Thus, for a random estimated matrix and a measurable choice of ties, an output $\widehat\pi$ satisfies

$$
\mathbb P(\widehat\pi\notin\Pi_G)
\le \sum_{j\ne i}\mathbb P\bigl(|\widehat\Gamma_{ji}-\Gamma_{ji}|\ge\delta\bigr)
\le p^2\max_{j\ne i}\mathbb P\bigl(|\widehat\Gamma_{ji}-\Gamma_{ji}|\ge\delta\bigr),
$$

where $\Pi_G$ is the set of topological orders of $G$. The non-strict tail counts errors exactly equal to $\delta$: the half-gap can close up to a tie, even though any smaller perturbation preserves a strict score separation.

## Depends on

- [The greedy EASE ordering rule](ease-ordering-rule.md)
- [Causal tail coefficient and its rank-based estimator](../causal-tail-coefficient.md)
- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md)

## Proof depends on

- [Exact causal tail coefficient asymmetry in heavy-tailed linear SCMs](../heavy-tailed-linear-scm-causal-tail-asymmetry.md): an incoming coefficient from a remaining proper ancestor is one; every incoming non-ancestor coefficient is at most $\eta$.
- [Population EASE returns a topological order](ease-population-order.md): use the proof's separation between a vertex with no remaining ancestor and a vertex with a remaining ancestor before each selection.

## Sources

- N. Gnecco, N. Meinshausen, J. Peters, and S. Engelke, *Causal discovery in heavy-tailed models*, Ann. Statist. 49 (2021), 1755–1778, [doi:10.1214/20-AOS2021](https://doi.org/10.1214/20-AOS2021), §3.2 and the event containment immediately after (35) in Appendix B.5 of [arXiv:1908.05097v3](https://arxiv.org/abs/1908.05097v3). The bound here uses the inclusive error events in that containment, without changing them to strict events when taking the union bound.
