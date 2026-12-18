# Joining the components of a graph by a path keeps its tree-width

Let $G$ be a finite simple graph with at least one vertex, each of whose connected components has
at least two vertices.
Choose one vertex in each component, list the chosen vertices in any order as
$v_1, \ldots, v_m$, and let $G'$ be the graph obtained from $G$ by adding the edges $v_i v_{i+1}$
for $1 \le i < m$. Then $G'$ is connected, and for every natural number $k$, $G'$ has
[tree-width at most $k$](has-treewidth-at-most.md) if and only if $G$ does.

Seppelt uses this step in his proof of his Theorem 5: "If $G$ has multiple connected components,
take one vertex from each component and connect them in a pathlike fashion. [...] The treewidth is
invariant under this operation", after deleting isolated vertices so that "every connected
component of $G$ contains at least two vertices" (Section 8, p. 82:14).

## Depends on

- [Tree-width at most $k$](has-treewidth-at-most.md)

## Proof depends on

- [Tree-width does not increase under taking minors](has-treewidth-at-most-2.md)
- [A graph with an edge has tree-width at least one](not-has-treewidth-at-most-zero-of-adj.md)
- [Tree-decomposition](tree-decomposition.md)

## Sources

- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 8, p. 82:14, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
