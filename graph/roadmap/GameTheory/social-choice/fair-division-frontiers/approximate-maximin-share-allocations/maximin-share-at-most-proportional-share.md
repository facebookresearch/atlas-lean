# The maximin share is at most the proportional share

Let $N$ be a nonempty finite set of $n$ agents and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$, with real values $v_i(g)$ of any sign. Let $\mu_i$ be agent $i$'s [maximin share](alpha-maximin-share-allocation.md): the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$ of a bundle $S$ of the allocation. Then:

1. $\mu_i \le v_i(M)/n$ for every agent $i$;
2. the [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) is scale-invariant: for every agent $i$ and every $\lambda > 0$, if $w_i(g) = \lambda v_i(g)$ for every good $g$, then agent $i$'s maximin share for the valuations $w$ is $\lambda \mu_i$;
3. an instance can be normalized: there are factors $c_j > 0$, one for each agent $j$, such that for the valuations $c_j v_j$ every agent $j$ with $\mu_j > 0$ has maximin share $1$; and there are factors $c_j > 0$ with $c_j v_j(M) = n$ for every agent $j$ with $\mu_j > 0$.

## Sources

- D. Kurokawa, A. D. Procaccia, J. Wang, "Fair Enough: Guaranteeing Approximate Maximin Shares", Journal of the ACM 65(2) (2018); EC 2016.
- J. Garg, S. Taki, "An Improved Approximation Algorithm for Maximin Shares", EC 2020; Artificial Intelligence 300 (2021), arXiv:1903.00029, Lemmas 2.3 and 2.4 (p. 4 of arXiv:1903.00029v3), for 1 and 2; Lemma 2.4 multiplies every agent's valuation by its own factor. Statement 3 is derived here from 1 and 2; Garg and Taki normalize the valuations so that $\mu_i = 1$ (Section 3, p. 5) or $v_i(M) = n$ (Definition 4.1, p. 16), and Kurokawa, Procaccia and Wang take values in $\mathbb{R}_+$ (Section 1.1, p. 8:2).
