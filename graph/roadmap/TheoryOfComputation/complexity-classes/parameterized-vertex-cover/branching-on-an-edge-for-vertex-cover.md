# Branching on an edge for vertex cover

Let $G$ be a finite simple graph, $k \ge 1$ an integer and $uv$ an edge of $G$. Write $G - w$ for the graph induced on the vertices other than $w$. Then $G$ has a
[vertex cover](../../../GraphTheory/independence-and-domination/vertex-covers/is-vertex-cover.md) of size at most $k$ if and only if $G - u$ or $G - v$ has a vertex cover of size at most $k - 1$. More precisely, if $C$ is a vertex
cover of $G - u$ then $C \cup \{u\}$ is a vertex cover of $G$, and likewise for $v$.

## Depends on

- [Vertex cover of a simple graph](../../../GraphTheory/independence-and-domination/vertex-covers/is-vertex-cover.md)
- [Induced graphs](../../../GraphTheory/algebraic-graph-theory/graph-homomorphisms-and-homomorphism-counts/graph-homomorphisms-cores-and-covers/induce.md)

## Proof depends on

None.

## Sources

- M. Cygan et al., [*Parameterized Algorithms*](https://parameterized-algorithms.mimuw.edu.pl/parameterized-algorithms.pdf#page=37), Springer, 2015, authors' version dated May 30, 2016, §1, pp. 5–6: every conflict is resolved only by refusing one of its two participants, the basis of the branching algorithm. The
  statement and proof here are written out with the change that added this page.