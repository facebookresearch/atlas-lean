# Immerman–Lander counting logic and the Weisfeiler–Leman method

Two finite graphs satisfy the same sentences of k-variable first-order logic with counting quantifiers exactly when Duplicator wins the k-pebble bijective counting game on them, and two-variable counting logic is characterized by colour refinement.

**Theorem (Immerman and Lander, 1990).** Let $C^k$ be first-order logic with counting quantifiers $\exists^{\ge m} x$ for all $m \ge 1$, using at most $k$ distinct variables. In the $k$-pebble counting game on finite graphs $G$ and $H$ there are $k$ pairs of pebbles; in each round Spoiler chooses a pebble pair, then chooses a set $X$ of vertices in one of the graphs, Duplicator answers with a set $Y$ of the same cardinality in the other graph, Spoiler places one pebble of the pair on a vertex $y \in Y$, and Duplicator places the other pebble on a vertex $x \in X$; Duplicator loses if at some point the map between the pebbled vertices of $G$ and $H$ is not a partial isomorphism. For $k \ge 1$: (i) $G$ and $H$ satisfy the same $C^k$-sentences if and only if Duplicator has a winning strategy in the $k$-pebble counting game of unbounded length; (ii) for $k = 2$, $G$ and $H$ satisfy the same $C^2$-sentences if and only if colour refinement (the one-dimensional Weisfeiler–Leman algorithm), run on the disjoint union of $G$ and $H$ so that colours are shared, yields for every stable colour the same number of vertices in $G$ as in $H$. Hence $C^2$-equivalence is decidable in polynomial time.

## Expansion

The game characterization is proved by induction on quantifier depth, matching each counting quantifier with a set move and its answer. For two variables, two vertices of the same graph have the same $C^2$-type if and only if they have the same stable colour, since a counting quantifier over neighbours computes the multiset of neighbour colours. The same holds for vertices of two graphs in which every stable colour has the same number of vertices. Without this condition it fails: in a graph with one vertex and in a graph with two vertices and no edge all vertices get the same colour, but only in the second graph $\exists^{\ge 2} y\, (y = y)$ holds. The colours must be comparable across the two graphs: refining each graph separately with independently allocated colour names can give false matches, for example a $4$-cycle and the edgeless graph on four vertices each stabilize in a single class of size four, although $\exists x\, \exists y\, E(x, y)$ distinguishes them; on the disjoint union the two classes receive different colours.

Key unstated prerequisites needed before this node is ready for formalization:

- Bijective counting pebble games and partial isomorphisms
- Colour refinement on disjoint unions with shared colours
- Correspondence between counting quantifiers and multisets of neighbour colours

## Depends on

- [Pebble games with counting and the Sherali–Adams hierarchy](../pebble-games/README.md)

## Proof depends on

- [Weisfeiler–Leman equivalence](../../../complexity-classes/weisfeiler-leman-complexity/equivalent.md)

## Sources

- N. Immerman and E. Lander, "Describing graphs: a first-order approach to graph canonization", in *Complexity Theory Retrospective*, Springer (1990), 59–81, [doi:10.1007/978-1-4612-4478-3_5](https://doi.org/10.1007/978-1-4612-4478-3_5) (Sections 3–4).
