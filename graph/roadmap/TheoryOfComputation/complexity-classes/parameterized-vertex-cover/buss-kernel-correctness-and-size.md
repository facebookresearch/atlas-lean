# Buss's kernel for vertex cover

Let $G$ be a finite simple graph and $k$ an integer. A vertex cover is a set of vertices meeting every edge. Starting with budget $k$, repeat either of these deletions until neither applies:

- Delete an isolated vertex without changing the budget.
- Choose a vertex whose current degree exceeds the remaining budget. Put it in the cover, delete it and decrease the budget by one.

Check for rejection at the start and after every deletion, before testing whether a rule applies: reject if the budget is negative or if it is zero and an edge remains.

Every run terminates. If it rejects, or if the remaining graph $H$ at budget $k'$ has more than $(k')^2$ edges, then $G$ has no vertex cover of size at most $k$. Otherwise the returned instance $(H,k')$ satisfies

$$
0\le k'\le k,\qquad |E(H)|\le (k')^2,\qquad |V(H)|\le 2(k')^2.
$$

In this last case $H$ has a vertex cover of size at most $k'$ if and only if $G$ has one of size at most $k$. The size bounds apply even when neither graph has such a cover.

## Depends on

- [Exhaustive vertex deletion for Buss's kernel](buss-reduction.md)
- [Vertex cover of a simple graph](../../../GraphTheory/independence-and-domination/vertex-covers/is-vertex-cover.md)
- [Finite edge set](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/edge-finset.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [The empty set as a vertex cover](../../../GraphTheory/independence-and-domination/vertex-covers/is-vertex-cover-empty.md)
- [Deleting an isolated vertex preserves the cover budget](delete-isolated-vertex.md)
- [Deleting a high-degree vertex costs one unit of cover budget](delete-high-degree-vertex.md)
- [Edge bound for a reduced yes-instance](reduced-edge-bound.md)
- [Vertex bound after the edge-count test](reduced-vertex-bound.md)

## Sources

- M. Cygan et al., [*Parameterized Algorithms*](https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf#page=20), Springer, 2015, authors' version dated May 30, 2016, pp. 4–6 (edge test, $2(k')^2$ vertex bound and zero budget), §2.1, pp. 18–19 (equivalence and direct rejection), §2.2.1, pp. 21–22 (reductions VC.1 and VC.2, Lemma 2.3 and Theorem 2.4), and p. 49 (attribution to Buss). The input in §2.2.1 has positive budget; here a negative budget denotes an infeasible instance.
- J. F. Buss and J. Goldsmith, *Nondeterminism within P*, SIAM Journal on Computing 22(3):560–572, 1993 (not read; unverified).
