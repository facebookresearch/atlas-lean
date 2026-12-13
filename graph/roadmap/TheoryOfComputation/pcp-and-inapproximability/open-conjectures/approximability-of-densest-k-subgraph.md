# Approximability threshold of Densest k-Subgraph

Densest $k$-Subgraph admits polynomial-time approximation within $O(n^{1/4+\varepsilon})$ for every $\varepsilon>0$, while hardness of approximation is known only for much smaller ratios. The open question asks for the true polynomial-time approximation threshold, in particular whether some polynomial ratio $n^{c}$ with $c>0$ is hard.

An instance is a pair $(G, k)$ of a finite simple graph $G = (V, E)$ with $n = |V| \ge 1$ vertices and an integer $1 \le k \le n$. For $S \subseteq V$ let $e(S)$ be the number of edges with both endpoints in $S$, and let $\operatorname{OPT}(G, k) = \max\{e(S) : S \subseteq V,\ |S| = k\}$. For a function $\rho \ge 1$, a polynomial-time $\rho$-approximation algorithm outputs on every instance a set $S$ with $|S| = k$ and $\rho(n)\,e(S) \ge \operatorname{OPT}(G, k)$. Set

$$
\alpha^{*} = \inf\bigl\{\alpha \ge 0 : \text{some polynomial-time algorithm is an } O(n^{\alpha})\text{-approximation}\bigr\}.
$$

**Question.** Determine $\alpha^{*}$, which satisfies $0 \le \alpha^{*} \le 1/4$. Concretely: (i) is there, for every $\varepsilon > 0$, a polynomial-time $n^{\varepsilon}$-approximation? (ii) Conversely, assuming $\mathsf{P} \ne \mathsf{NP}$ (or another standard worst-case hypothesis), is approximation within $n^{c}$ hard for some constant $c > 0$, and is $\alpha^{*} = 1/4$?

If $\mathsf{P} = \mathsf{NP}$ then $\alpha^{*} = 0$, so any hardness answer to (ii) is conditional. When $\operatorname{OPT}(G, k) = 0$ every $k$-set is an optimal answer.

## Depends on

- [Instances of DENSEST k-SUBGRAPH](../../np-completeness/graph-covering-and-domination/densest-k-subgraph/densest-ksubgraph-instance.md)
- [Feasibility for DENSEST k-SUBGRAPH](../../np-completeness/graph-covering-and-domination/densest-k-subgraph/densest-ksubgraph-feasible.md)

## Proof depends on

None.

## What would settle it

A polynomial-time $n^{o(1)}$-approximation settles (i) positively and shows $\alpha^{*} = 0$. A reduction showing that approximation within $n^{c}$ is hard for some $c > 0$ under $\mathsf{P} \ne \mathsf{NP}$ settles (ii) for that $c$; matching the exponent $1/4$ of Bhaskara, Charikar, Chlamtac, Feige and Vijayaraghavan from both sides determines $\alpha^{*}$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Bhaskara, Charikar, Chlamtac, Feige and Vijayaraghavan gave an $O(n^{1/4+\varepsilon})$-approximation for every $\varepsilon > 0$. On the hardness side, Raghavendra and Steurer showed hardness within every constant assuming the Small-Set Expansion Hypothesis, and Manurangsi's STOC 2017 paper proved almost-polynomial ratio hardness assuming the Exponential Time Hypothesis. Following the October–November 2026 refutations of ETH and Gap-ETH (including Mazor and Pass, ECCC TR26-347, unrefereed; see also MIT Hardness Group, arXiv:2611.02650v2, unrefereed), a 2026 revision of Manurangsi's paper (arXiv:1611.05991v3, unrefereed) notes that ETH and Gap-ETH are refuted and restates the same reduction under a weaker Almost-Exponential Time Hypothesis, ruling out approximation within $2^{(\log n)^{1-\varepsilon}}$ under that surviving hypothesis.

## Sources

- A. Bhaskara, M. Charikar, E. Chlamtac, U. Feige and A. Vijayaraghavan, "Detecting high log-densities: an $O(n^{1/4})$ approximation for densest $k$-subgraph", STOC 2010; [arXiv:1001.2891](https://arxiv.org/abs/1001.2891).
- P. Manurangsi, "Almost-polynomial ratio ETH-hardness of approximating densest $k$-subgraph", Proceedings of the 49th ACM Symposium on Theory of Computing (STOC 2017).
- P. Manurangsi, "Almost-polynomial ratio almost-ETH-hardness of approximating densest $k$-subgraph", revised version, [arXiv:1611.05991v3](https://arxiv.org/abs/1611.05991v3) (2026). The revision is unrefereed.
- P. Raghavendra and D. Steurer, "Graph expansion and the unique games conjecture", STOC 2010; [author's page](https://www.dsteurer.org/paper/expansion/).
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- MIT Hardness Group, J. Brunner, E. D. Demaine, F. Frei, T. Gomez, M. Hecher, J. Li, J. Lynch, "ETH is Dead, Long Live SH", unrefereed preprint, [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2).
