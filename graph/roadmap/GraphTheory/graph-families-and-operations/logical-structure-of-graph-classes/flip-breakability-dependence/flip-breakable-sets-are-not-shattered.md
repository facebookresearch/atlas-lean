# Large flip-breakable sets are not monadically shattered

Let $\varphi(x, y)$ be a first-order formula over the signature of coloured graphs and let $k\in\mathbb N$. There are numbers $r_\varphi$ and $m_{\varphi,k}$ in $\mathbb N$, where $r_\varphi$ depends only on $\varphi$ and not on $k$, such that no simple undirected graph $G$ contains a finite set $W$ of at least $m_{\varphi,k}$ vertices with both of the following properties:

- $\varphi$ [monadically shatters](monadic-shattering.md) $W$ in $G$;
- $W$ is [$(r_\varphi,k)$-flip-breakable](flip-breakable-vertex-sets.md) in $G$.

## Remarks

The source's claims beyond the statement above. Its proof (STOC 2024, proof of Lemma 4.3, pp. 1557–1558; full version, proof of Lemma 8.10, pp. 31–32) takes $r_\varphi$ to be the Gaifman radius of $\varphi$ given by [A bounded colouring decides a formula on distant pairs](gaifman-colouring-of-distant-pairs.md), and $m_{\varphi,k}=3(t+1)$, where $s$ is the number of colours used by $\varphi$ and $t$ is the number of colours that the same result gives for formulas of the quantifier rank of $\varphi$ over the signature of $(s\cdot k)$-coloured graphs.

## Depends on

- [Shattering a vertex set by a formula](monadic-shattering.md)
- [Flip-breakable vertex sets](flip-breakable-vertex-sets.md)

## Proof depends on

- [A bounded colouring decides a formula on distant pairs](gaifman-colouring-of-distant-pairs.md)
- [Recovering adjacency from a colored flip](recovering-adjacency.md)
- [Flips on a bounded vertex partition](k-flips.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, Section 4, Lemma 4.3 and its proof (pp. 1557–1558); [full version](https://arxiv.org/abs/2403.15201v2), Section 8.2, Lemma 8.10 and its proof (pp. 31–32).
