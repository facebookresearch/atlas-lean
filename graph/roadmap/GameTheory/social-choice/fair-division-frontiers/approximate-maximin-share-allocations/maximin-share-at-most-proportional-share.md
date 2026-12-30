# The maximin share is at most the proportional share

Let $N$ be a nonempty finite set of $n$ agents and $M$ a finite, possibly empty set of indivisible goods. Assume equality is decidable on both sets. In a valuation profile $v$, agent $i$ assigns each good $g$ an arbitrary real value $v_i(g)$ and each bundle $S \subseteq M$ the value $v_i(S) = \sum_{g \in S} v_i(g)$.

An allocation assigns each good to exactly one agent, allowing empty bundles. Agent $i$'s [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) $\mu_i(v)$ is the maximum, over all allocations, of the smallest value that $i$ assigns to any agent's bundle.

1. For every agent $i$, the maximin share is at most the proportional share: $\mu_i(v) \le v_i(M)/n$.
2. For any agent $i$ and any real $\lambda > 0$, if a profile $w$ satisfies $w_i(g) = \lambda v_i(g)$ for every good $g$, then $\mu_i(w) = \lambda \mu_i(v)$, regardless of the other agents' valuations in $w$.
3. There are positive real factors $c_i$ for all agents such that the profile $w_i(g) = c_i v_i(g)$ satisfies $\mu_i(w) = 1$ for every agent $i$ with $\mu_i(v) > 0$.
4. There are also positive real factors $d_i$ for all agents such that $\sum_{g \in M} d_i v_i(g) = n$ for every agent $i$ with $\mu_i(v) > 0$.

## Sources

- D. Kurokawa, A. D. Procaccia, J. Wang, "Fair Enough: Guaranteeing Approximate Maximin Shares", Journal of the ACM 65(2) (2018), Article 8; preliminary versions at EC 2014 (A. D. Procaccia and J. Wang) and AAAI 2016, as stated on p. 8:1.
- J. Garg, S. Taki, "An Improved Approximation Algorithm for Maximin Shares", EC 2020; Artificial Intelligence 300 (2021), arXiv:1903.00029, Lemmas 2.3 and 2.4.
