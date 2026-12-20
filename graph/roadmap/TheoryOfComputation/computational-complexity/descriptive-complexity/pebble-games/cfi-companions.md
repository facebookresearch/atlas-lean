# The two parity companions of a multigraph

Let $M$ be a finite undirected multigraph with vertices $v_1,\ldots,v_n$, $n\ge 1$. Write
$E(v)$ for the incident edges of $v$; parallel edges are distinct. Form two colored graphs.
Both have two nodes $e^0,e^1$ for each edge $e$ of $M$, with a color unique to $e$.

In the first graph, for each $v$ add a node $v^S$ for every even-sized subset $S\subseteq E(v)$.
In the second graph do the same except that at $v_1$ use the odd-sized subsets instead.
All nodes $v^S$ have the color of $v$; the vertex and edge colors are all distinct from one another.

In either graph, for each $e\in E(v)$ join $v^S$ to $e^1$ if $e\in S$ and to $e^0$ otherwise.
There are no other edges. Local isomorphisms in games on these companions must respect colors.

## Depends on

- [Finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)
- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)

## Proof depends on

None.

## Related topics

- [The plain game and its local-isomorphism test](plain-game.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.2, pp. 37–38, construction of the CFI companions and footnote 5.
