# Higher entropy and strong conjugacy of reversible two-dimensional automata are recursively inseparable

This node covers the two-dimensional, reversible counterpart of [the recursive inseparability for one-sided automata](entropy-gap-and-strong-conjugacy-are-recursively-inseparable.md), from which the undecidability of [conjugacy](conjugacy-of-cellular-automata-is-undecidable.md) follows for reversible two-dimensional automata.

**Statement.** Consider pairs $(F, G)$ of reversible two-sided [cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) in dimension two, given by their local rules. Let $P$ be the set of pairs with $h(F) > h(G)$, and $Q$ the set of strongly conjugate pairs in which $F$ and $G$ have entropy $0$, with $h$ the topological entropy. The sets $P$ and $Q$ are recursively inseparable: no set $R$ with $P \subseteq R$ and $R \cap Q = \emptyset$ is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Expansion

One step of the proof that is worked out in the pages below is conditional. The pair of automata computed from a tile set $T$ has an entropy gap when $T$ admits a valid tiling of the plane only if the number of infinite paths is bounded, and this rests on the [bound for the tile set SNAKES](disjoint-infinite-snakes-in-one-tiling.md), which is a goal. The other steps do not use the bound: the path rules, the equivalence of an infinite path with a tiling, and the strong conjugacy with entropy $0$ when there is no tiling.

The steps of a proof have pages, listed below under the proof prerequisites. They use [path rules](path-rules-on-the-square-grid.md) and two automata that [move symbols along paths](moving-symbols-along-paths-with-and-without-a-twist.md). It remains to compare them with the proof in the source:

- orientations of the full shift $A^{\mathbb Z^2}$, their valid paths, and acyclic orientations (Section 5.1, p. 14);
- the undecidability of whether a given acyclic orientation admits an infinite valid path, which the source takes from Kari's 1994 paper on reversibility and surjectivity problems (Proposition 9), and Proposition 10 (p. 14), which uses Meyerovitch's bound on the number of [disjoint infinite valid paths](disjoint-infinite-snakes-in-one-tiling.md);
- the two reversible automata of the source, closed into a ring and into a Möbius strip (pp. 15–17).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite paths of acyclic path rules are undecidable](infinite-paths-of-acyclic-path-rules-are-undecidable.md)
- [Disjoint infinite valid paths of the tile set SNAKES in one tiling](disjoint-infinite-snakes-in-one-tiling.md), a goal, for the entropy gap
- [Moving symbols along the paths of a path rule, with and without a twist](moving-symbols-along-paths-with-and-without-a-twist.md)
- [The tiling problem is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Section 5.1, with the definitions of orientations, Propositions 9 and 10, the construction, and Theorem 4 (pp. 14–17).
