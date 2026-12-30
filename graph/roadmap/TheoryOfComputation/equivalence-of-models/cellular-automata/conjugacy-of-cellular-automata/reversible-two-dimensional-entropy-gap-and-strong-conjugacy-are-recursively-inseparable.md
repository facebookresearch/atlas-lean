# Higher entropy and strong conjugacy of reversible two-dimensional automata are recursively inseparable

This node covers the two-dimensional, reversible counterpart of [the recursive inseparability for one-sided automata](entropy-gap-and-strong-conjugacy-are-recursively-inseparable.md), from which the undecidability of [conjugacy](conjugacy-of-cellular-automata-is-undecidable.md) follows for reversible two-dimensional automata.

**Statement.** Consider pairs $(F, G)$ of reversible two-sided [cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) in dimension two, given by their local rules. Let $P$ be the set of pairs with $h(F) > h(G)$, and $Q$ the set of strongly conjugate pairs in which $F$ and $G$ have entropy $0$, with $h$ the topological entropy. The sets $P$ and $Q$ are recursively inseparable: no set $R$ with $P \subseteq R$ and $R \cap Q = \emptyset$ is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Expansion

A good expansion adds, from a settling source, pages for:

- orientations of the full shift $A^{\mathbb Z^2}$, their valid paths, and acyclic orientations (Section 5.1, p. 14);
- the undecidability of whether a given acyclic orientation admits an infinite valid path, which the source takes from Kari's 1994 paper on reversibility and surjectivity problems (Proposition 9);
- Meyerovitch's bound on the number of disjoint infinite valid paths in one configuration, and the undecidability of Proposition 10 (p. 14);
- the two reversible automata that simulate a two-track shift along valid paths, closed into a ring and into a Möbius strip, with their strong conjugacy when all valid paths are finite and their entropy gap otherwise (pp. 15–17).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Section 5.1, with the definitions of orientations, Propositions 9 and 10, the construction, and Theorem 4 (pp. 14–17).
