# Belovs: learning graphs and triangle finding in $O(n^{35/27})$ queries

Belovs introduced learning graphs, a combinatorial way to build span programs, proving that the complexity of a learning graph bounds quantum query complexity, and used them to show that triangle finding needs only $O(n^{35/27})$ quantum queries.

**Theorem (Belovs, 2012).** (a) For every Boolean function $f : \{0,1\}^m \to \{0,1\}$ and every learning graph $\mathcal{G}$ for $f$, the bounded-error quantum query complexity satisfies $Q(f) = O(\mathcal{C}(\mathcal{G}))$, where $\mathcal{C}(\mathcal{G})$ is the complexity of $\mathcal{G}$ (the geometric mean of its negative and positive complexities). (b) Consequently, for the problem of deciding whether an $n$-vertex graph given by its adjacency matrix ($m = \binom{n}{2}$ variables) contains a triangle, $Q = O(n^{35/27})$. More generally, every function with constant-size $1$-certificates has quantum query complexity $o(m^{3/4})$ in the sense of the paper.

## Expansion

A learning graph is a directed acyclic graph whose vertices are subsets of variables, with weighted arcs that add one variable at a time; the positive complexity uses flows from the empty set to $1$-certificates of each positive input, and the negative complexity uses the arc weights. From a learning graph one constructs a span program whose witness size equals its complexity; Reichardt's theorem that the negative-weight adversary bound and span program witness size characterize quantum query complexity then gives (a). For triangles, a carefully staged learning graph loading random vertex subsets and edges yields exponent $35/27$.

Key unstated prerequisites needed before this node is ready for formalization:

- Span programs, their witness size, and Reichardt's characterization of bounded-error query complexity by span programs.
- Learning graphs, flows to certificates and the complexity measure.
- The staged learning graph for triangle detection and its complexity calculation.

## Depends on

- [Generalized adversary lower bound](../../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/generalized-adversary-lower-bound.md)

## Proof depends on

- [Generalized adversary lower bound](../../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/generalized-adversary-lower-bound.md)

## Sources

- A. Belovs, “Span programs for functions with constant-sized 1-certificates”, *Proceedings of the forty-fourth annual ACM symposium on Theory of computing* (2012), 77–84, [doi:10.1145/2213977.2213985](https://doi.org/10.1145/2213977.2213985) (main results, stated in the abstract and Section 1).
