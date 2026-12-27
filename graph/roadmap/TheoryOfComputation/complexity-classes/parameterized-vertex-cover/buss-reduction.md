# Exhaustive vertex deletion for Buss's kernel

Let $G$ be a simple graph on a finite set $V$ given by an enumeration of the vertices and tests for equality and adjacency. Given an integer $k$, start with the active set $S=V$ and budget $b=k$. The current graph is $H=G[S]$. Count its vertices by $|S|$, its edges by the number of unordered adjacent pairs in $S$, and the degree of $v\in S$ by the number of its neighbors in $S$.

A run uses the following rules, recomputing degrees in the current graph after each deletion:

- A negative budget means rejection. At budget zero, reject if any edge remains.
- Otherwise, delete an isolated vertex from $S$ without changing $b$, or select a vertex of degree greater than $b$ for the cover, delete it from $S$ and decrease $b$ by one. When several deletions are possible, any one may be used.
- When neither deletion applies, return $(H,b)$ for the edge-count test.

## Depends on

- [Simple graphs](../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Induced graphs](../../../GraphTheory/algebraic-graph-theory/graph-homomorphisms-and-homomorphism-counts/graph-homomorphisms-cores-and-covers/induce.md)
- [Degree at a vertex](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)
- [Finite edge set](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/edge-finset.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

None.

## Sources

- M. Cygan et al., [*Parameterized Algorithms*](https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf#page=37), Springer, 2015, authors' version dated May 30, 2016, §2.2.1, pp. 21–22 (reductions VC.1 and VC.2 and their exhaustive application); pp. 4–6 (changing budget and the zero-budget test). The book poses the problem for positive input budgets on p. 21. Negative budgets here denote infeasible instances by convention.
