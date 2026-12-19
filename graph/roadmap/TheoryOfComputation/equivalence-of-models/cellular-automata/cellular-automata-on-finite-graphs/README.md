# Cellular automata on finite graphs

The finite-graph satisfiability problem varies the local rule and asks whether *some* finite graph witnesses a fixed orbit property. The Cayley-graph problem instead fixes the graph and asks which local rules satisfy a fixed orbit property on it.

## Orbit logic and graph logic

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)
- [Quantifier prefix signature of a prenex MSO formula](mso-quantifier-prefix-signature.md)
- [Representing configurations and one CA step in MSO](representing-ca-configurations-in-mso.md)
- [From orbit formulas and local rules to MSO](translate-orbit-formulas-to-mso.md)
- [Coding assignments in cellular automaton orbits](coding-assignments-in-orbits.md)
- [From MSO to a local rule and an orbit formula on connected graphs](translate-mso-on-connected-graphs.md)

## Finite satisfiability

- [Compiling an input word into an initially blank-tape machine](compile-an-input-word-into-a-blank-tape-machine.md)
- [Halting on an initially empty tape](blank-tape-halting.md)
- [Halting at the rightmost visited tape cell](halting-at-the-rightmost-visited-cell.md)
- [Turing computations on finite grids](finite-grid-computation-encoding.md)
- [Ruling out spurious disconnected finite witnesses](disconnected-finite-witnesses.md)
- [Undecidability of finite-graph satisfiability for a fixed orbit sentence](finite-graph-orbit-satisfiability.md)

## Grid minors and fixed-graph model checking

- [Finite and infinite grid minors in bounded-degree graphs](grid-minors-for-mso.md)
- [Interpreting grids and tilings in bounded-degree MSO](grid-interpretations-in-mso.md)
- [Fixed-prefix MSO on arbitrarily large finite grid minors](fixed-prefix-mso-on-large-grid-minors.md)
- [Harel’s reduction for recurrent tilings](harel-recurrent-tiling-reduction.md)
- [Hardness of recurrent tiling of the quadrant](recurrent-quadrant-tiling.md)
- [Fixed-prefix MSO on an infinite grid minor](fixed-prefix-mso-on-an-infinite-grid-minor.md)
- [Thick ends of non-virtually-free Cayley graphs](thick-ends-of-non-virtually-free-groups.md)
- [Passing from a thick end to an infinite grid minor](infinite-grid-input-on-cayley-graphs.md)
- [The MSO decision procedure on virtually free groups](mso-decision-input-on-virtually-free-groups.md)
- [A fixed orbit sentence on Cayley graphs of bounded generator number](fixed-orbit-sentence-on-cayley-graphs.md)
- [The treewidth criterion for fixed-formula orbit model checking](treewidth-and-fixed-orbit-model-checking.md)

The related first assertion of Corollary 16 fixes a degree bound $D$. It states that there is an orbit sentence for which model checking on each fixed connected graph of degree at most $D$ is computable exactly when that graph has finite treewidth. This criterion is separate from finite satisfiability (Corollary 17) and from the second, Cayley-graph assertion of Corollary 16.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §§3–4, especially Corollaries 16–17, pp. 154:15–154:16.
