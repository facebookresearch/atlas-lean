# Representing configurations and one CA step in MSO

The translation into MSO represents a configuration by a tuple of vertex sets. The tuple assignments cover all configurations. Equality is tested vertex by vertex; the one-step relation is tested by checking the local rule at each vertex. The latter test counts occurrences of states up to the rule’s cap at the ends of labeled walks of bounded length.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)

## Proof depends on

None.

## Expansion

Specify the tuple coding and the MSO tests for equality and for one application of the local rule.

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §3.1, proof outline immediately before Theorem 8, p. 154:7.
