# Maximin shares for additive goods

Let $n\ge 1$ be an integer, let $[n]=\{1,\ldots,n\}$ index agents with equal entitlements, and let $M$ be a finite set of indivisible goods, possibly empty. Each agent $i\in[n]$ assigns a weight $w_i(g)\in\mathbb R$ to each good $g\in M$. The value of a bundle $S\subseteq M$ is $v_i(S)=\sum_{g\in S}w_i(g)$, with the empty sum equal to zero.

Write $\mathcal A_n(M)$ for the set of ordered tuples $B=(B_1,\ldots,B_n)$ of pairwise disjoint subsets of $M$ whose union is $M$. Bundles may be empty. When $B$ is used as an allocation, agent $i$ receives $B_i$.

The [**maximin share**](../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md) of agent $i$ is

$$
\mu_i=\max_{B\in\mathcal A_n(M)}\min_{t\in[n]}v_i(B_t).
$$

The inner minimum uses agent $i$'s valuation for every bundle, regardless of its recipient. For $\alpha\in\mathbb R$, an allocation $B$ gives an **$\alpha$-maximin-share guarantee** if $v_i(B_i)\ge\alpha\mu_i$ for every $i\in[n]$. This condition also applies when $\mu_i=0$.

In a *goods instance* the weights are nonnegative, and the factors of interest are $\alpha\in[0,1]$. There, every allocation gives a $0$-maximin-share guarantee, and for $0<\alpha\le1$ the allocations that give an $\alpha$-maximin-share guarantee are the [$\alpha$-MMS allocations](fair-division-frontiers/approximate-maximin-share-allocations/alpha-maximin-share-allocation.md).

## Sources

- Tomer Ezra and Tamar Garbuz, *Improved Impossibility Bounds for Maximin Share Allocations*, arXiv:2609.15085v2 (2026), §1.1, goods model, maximin share, and MMS approximation. <https://arxiv.org/abs/2609.15085v2>
