# Independent set games

Let $X$ be a [finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) with vertex set $\mathcal V(X)$, and let $t$ be a positive integer. Write $[t]=\{1,2,\ldots,t\}$. The $t$-independent set game for $X$ is the [two-prover one-round game](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md) with question set $[t]$ for both players, answer set $\mathcal V(X)$, and predicate

$$
V:[t]\times[t]\times\mathcal V(X)\times\mathcal V(X)\longrightarrow\{0,1\}.
$$

For $i,j\in[t]$ and $u,v\in\mathcal V(X)$, the condition $V(i,j;u,v)=1$ holds if and only if $u=v$ when $i=j$, and $u,v$ are distinct nonadjacent vertices when $i\ne j$.

The uniform $t$-independent set game uses the distribution $\pi_u$ on $[t]\times[t]$ given by

$$
\pi_u(i,j)=\frac{1}{t^2}.
$$

The diagonally weighted $t$-independent set game uses

$$
\pi_d(i,j)=\frac{1}{2t}\delta_{i,j}+\frac{1}{2t^2},
$$

where $\delta_{i,j}$ equals $1$ if $i=j$ and $0$ otherwise. Write $(X,t)$ for the diagonally weighted game.

The parameter $t=0$ is excluded. If $\mathcal V(X)$ is empty, the answer set and the domain of the predicate are empty.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Two-prover one-round game and its value](../../../../TheoryOfComputation/pcp-and-inapproximability/two-prover-games-and-parallel-repetition/two-prover-one-round-game.md)

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, "Gap-preserving reductions and RE-completeness of independent set games", in *2025 IEEE 66th Annual Symposium on Foundations of Computer Science (FOCS 2025)*, IEEE, 2025, pp. 1074–1090, doi:10.1109/FOCS63196.2025.00056; full version arXiv:2505.05253v2, <https://arxiv.org/abs/2505.05253v2>: Definition 2.6.
