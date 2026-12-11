# The treewidth criterion for fixed-formula orbit model checking

The treewidth argument in Corollary 16 has two parts: obtaining large grid minors on the unbounded-treewidth side and obtaining a decision procedure on the finite-treewidth side. Its graph is fixed, connected and of bounded degree, but need not be finite. The input to the decision problem is the local rule.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Finite and infinite grid minors in bounded-degree graphs](grid-minors-for-mso.md)

## Proof depends on

- [Fixed-prefix MSO on arbitrarily large finite grid minors](fixed-prefix-mso-on-large-grid-minors.md)
- [Grid theorem (Robertson–Seymour)](../../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [From MSO to a local rule and an orbit formula on connected graphs](translate-mso-on-connected-graphs.md)
- [From orbit formulas and local rules to MSO](translate-orbit-formulas-to-mso.md)

## Expansion

Distinguish the finite grid theorem from the grid-minor implication needed for a possibly infinite graph. Isolate the computability argument on a fixed graph of finite treewidth, not an algorithm that takes a finite graph as input.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §4, first assertion of Corollary 16 and its preceding paragraph, pp. 154:15–154:16 (references [14], [36], [39], [40]).
