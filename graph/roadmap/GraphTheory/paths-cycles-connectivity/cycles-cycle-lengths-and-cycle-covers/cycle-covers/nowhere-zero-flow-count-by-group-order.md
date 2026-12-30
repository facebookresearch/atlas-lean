# The number of nowhere-zero flows depends only on the group order

Let $G$ be a finite loopless multigraph with vertex set $V$, edge set $E$, and a fixed orientation. Let $\Gamma$ be a finite abelian group of order $q$. The number of nowhere-zero $\Gamma$-flows depends only on $q$ (Tutte). Explicitly, it is

$$
\sum_{A\subseteq E}(-1)^{|E|-|A|}q^{|A|+c(A)-|V|},
$$

where $c(A)$ counts the connected components of the spanning subgraph on the edge set $A$, including isolated vertices. In particular, for finite abelian groups of equal order, the existence of a nowhere-zero flow over one implies existence over the other.

## Expansion

A good expansion first compares the statement with Theorem 6.3.1 and Corollary 6.3.2 of the book cited below. It then states separately the number $q^{|A|+c(A)-|V|}$ of all $\Gamma$-flows that vanish outside an edge set $A$, and the inclusion and exclusion over the edges with label zero.

## Depends on

- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)
- [Spanning subgraph of a multigraph on an edge set](../../../matchings-and-flows/network-flows/flow-polynomials/spanning.md)

## Proof depends on

- [Counting a union by its intersections](../../../../Combinatorics/elementary-enumeration/inclusion-exclusion-principle/counting-a-union-by-its-intersections.md)

## Sources

- R. Diestel, *Graph Theory*, 6th ed. (2025), §6.3, Theorem 6.3.1, for Tutte's theorem (1954) that the number depends only on the order of the group, and Corollary 6.3.2, for the last sentence (not read; unverified).
- The explicit formula is derived here. For cyclic groups it is the value of the [flow polynomial of a multigraph](../../../matchings-and-flows/network-flows/flow-polynomials/flow-polynomial.md) at $q$.
