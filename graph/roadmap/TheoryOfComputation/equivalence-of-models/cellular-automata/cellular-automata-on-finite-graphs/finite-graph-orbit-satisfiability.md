# Undecidability of finite-graph satisfiability for a fixed orbit sentence

There is a first-order sentence $\phi$ about cellular automaton orbits for which the following problem is undecidable. The input is a local rule $f$, given by its finite table for the fixed label sets. Does there exist a finite labeled graph $G$ such that $F_{G,f}\models\phi$? Here $F_{G,f}$ is the global map on configurations, and the orbit relation in $\phi$ is one step of this map.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From MSO to a local rule and an orbit formula on connected graphs](translate-mso-on-connected-graphs.md)
- [Turing computations on finite grids](finite-grid-computation-encoding.md)
- [Ruling out spurious disconnected finite witnesses](disconnected-finite-witnesses.md)
- [Halting on an initially empty tape](blank-tape-halting.md)

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §4, Corollary 17 and the paragraph immediately preceding it, p. 154:16.
