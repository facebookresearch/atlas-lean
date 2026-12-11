# Ruling out spurious disconnected finite witnesses

Corollary 17 allows the finite witness graph to be disconnected. The equivalence in Theorem 9 applies to connected graphs; it gives no conclusion on a disconnected input graph.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [From MSO to a local rule and an orbit formula on connected graphs](translate-mso-on-connected-graphs.md)
- [Turing computations on finite grids](finite-grid-computation-encoding.md)

## Expansion

For the reduction from halting, let $f_M$ be the rule produced from a machine $M$. Establish soundness for the *same* orbit sentence $\phi$ on disconnected finite graphs: if $M$ does not halt, no such graph $G$ may satisfy $F_{G,f_M}\models\phi$. The sentence must be independent of $M$; the finite witness may not be assumed connected.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §3.2, Theorem 9, p. 154:9 (connected graphs and prefix signatures), and §4, Corollary 17, p. 154:16 (arbitrary finite witnesses).
