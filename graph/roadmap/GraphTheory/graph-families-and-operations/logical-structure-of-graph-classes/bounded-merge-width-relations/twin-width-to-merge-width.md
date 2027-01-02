# Bounded twin-width implies bounded merge-width

Let $G$ be a nonempty finite simple graph of twin-width at most $d$, for a nonnegative integer $d$. For every integer radius $r\ge 1$ its merge-width satisfies

$$
\mathrm{mw}_r(G) \le 2 + \sum_{i=1}^{r} d^i.
$$

In particular, a class with a uniform bound on twin-width has bounded merge-width: for each fixed $r$ the right-hand side is independent of the graph.

## Proof

Take a contraction sequence witnessing twin-width at most $d$. Its partitions run from singletons to one part, merging two parts at a time. In the red graph of a partition, two distinct parts are adjacent if the pairs between them include both an edge and a nonedge of $G$. Every red graph in the sequence has maximum degree at most $d$.

For the partition $\mathcal P_t$, let $R_t$ contain every pair of distinct vertices whose parts coincide or are joined by a red edge. As parts merge, a pair already in $R_t$ stays there: a mixed pair of parts remains mixed when enlarged, unless the two parts coalesce. Between parts not joined in red, all unresolved pairs have the same adjacency. Thus $(\mathcal P_t,R_t)$ gives a merge sequence.

A path of length at most $r$ in $(V(G),R_t)$ stays in its current part or crosses one red edge at each step. It therefore meets only parts within distance $r$ of its starting part in the red graph. There are at most $1+\sum_{i=1}^r d^i$ such parts, by counting walks from that part. The width of this merge step counts parts of $\mathcal P_{t-1}$, not $\mathcal P_t$. Only the newly merged part splits when counted in $\mathcal P_{t-1}$, adding at most one. This gives the claimed bound at every step.

## Depends on

- [Twin-width via the red graphs of a contraction sequence](../bounded-flip-width-contains-bounded-expansion-and-twin-width.md)
- [Radius-$r$ merge-width](../merge-width.md)

## Proof depends on

- [Contraction sequences and red graphs](../bounded-flip-width-contains-bounded-expansion-and-twin-width.md)
- [Merge sequences and the preceding-partition width convention](../merge-width.md)

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Example 1.3, Theorem 1.4 and Section 7.1, Lemma 7.2 (p. 36). The comparison after Theorem 1.11 notes that a supplied width-$d$ contraction sequence converts to a construction sequence in time $O_d(|V(G)|)$.
