# From orbit formulas and local rules to MSO

Fix the vertex and edge label sets. There is a computable translation $\tau$ taking a first-order orbit sentence $\phi$ and a cellular automaton local rule $f$ to an MSO sentence over those labels. For every labeled graph $G$, finite or infinite, the global map induced by $f$ satisfies

$$
F_{G,f}\models\phi \quad\Longleftrightarrow\quad G\models\tau(\phi,f).
$$

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)

## Proof depends on

- [Representing configurations and one CA step in MSO](representing-ca-configurations-in-mso.md)

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §3.1, Theorem 8 and the configuration coding immediately preceding it, p. 154:7.
