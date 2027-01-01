# Merge-width

Let $G=(V,E)$ be a nonempty finite simple graph. Write $\binom{V}{2}$ for the unordered pairs of distinct vertices and $AB$ for those with one endpoint in $A$ and the other in $B$. In particular, $AA=\binom{A}{2}$.

A **merge sequence** of $G$ consists of states $(\mathcal P_1,R_1),\ldots,(\mathcal P_m,R_m)$ satisfying three conditions:

1. The partitions $\mathcal P_t$ of $V$ start at the partition into singletons and end at the one-part partition. Each partition is coarser than or equal to the preceding one.
2. The sets of resolved pairs increase: $R_1\subseteq\cdots\subseteq R_m\subseteq\binom{V}{2}$.
3. For every $t$ and every $A,B\in\mathcal P_t$, including $A=B$, the unresolved pairs $AB\setminus R_t$ are either all edges or all non-edges of $G$.

For $r\in\mathbb N\cup\{\infty\}$, define the state width $w_r(\mathcal P,R)$ as follows: take the maximum, over vertices $v$, of the number of parts $r$-reachable from $v$. These are the parts containing an endpoint of a path of length at most $r$ from $v$ in $(V,R)$, the graph of resolved pairs, not the graph $G$. At $r=\infty$ they are the parts meeting the connected component of $v$ in $(V,R)$.

For $m\ge 2$, the radius-$r$ width of a merge sequence is

$$
\max_{2\le t\le m} w_r(\mathcal P_{t-1},R_t).
$$

If $m=1$, the singleton partition is already the one-part partition, so $G$ has one vertex. In this case take the width to be $w_r(\mathcal P_1,R_1)=1$: the length-zero path reaches the sole part. Equivalently, repeat the state once before taking the maximum.

The indices matter: count the **old** parts using the **new** resolved pairs, before any of those parts are merged. The **radius-$r$ merge-width** $\mathrm{mw}_r(G)$ is the minimum of this width over all merge sequences of $G$. A class $\mathcal C$ has **bounded merge-width** if, for every finite $r\in\mathbb N$, there is a bound $k_r$ such that $\mathrm{mw}_r(G)\le k_r$ for every $G\in\mathcal C$. The bound may depend on $r$.

The [width equivalence lemma](merge-width-construction/merge-and-construction-width-equivalence.md) shows that minimizing the radius-$r$ width over construction sequences gives the same $\mathrm{mw}_r(G)$.

See also the [construction-sequence definition](merge-width-model-checking/construction-sequences.md).

## Sources

- Jan Dreier and Szymon Toruńczyk, “Merge-width and First-Order Model Checking,” STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259). Full version: [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), §1, boxed definition “Merge-width” and Remark 1.1(1); §3.1, Definitions 3.1 and 3.2 and the paragraph preceding Definition 3.1, for reachability and state width.
