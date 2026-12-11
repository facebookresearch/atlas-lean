# From MSO to a local rule and an orbit formula on connected graphs

Fix the vertex and edge label sets. There are computable transformations taking an MSO sentence $\Psi$ to a first-order orbit sentence $\phi$ and a cellular automaton local rule $f$. For every labeled graph $G$ connected after directions and labels are forgotten,

$$
G\models\Psi \quad\Longleftrightarrow\quad F_{G,f}\models\phi.
$$

If $\Psi$ is prenex, the output $\phi$ depends only on its prefix signature; this restriction is not placed on $f$.

## Depends on

- [Cellular automata on labeled graphs and first-order logic on their orbits](cellular-automata-on-labeled-graphs-and-first-or.md)
- [Monadic second-order logic on labeled graphs](mso-on-labeled-graphs.md)
- [Quantifier prefix signature of a prenex MSO formula](mso-quantifier-prefix-signature.md)

## Proof depends on

- [Coding assignments in cellular automaton orbits](coding-assignments-in-orbits.md)

## Sources

- Guillaume Theyssier, [*FO Logic on Cellular Automata Orbits Equals MSO Logic*](https://doi.org/10.4230/LIPIcs.ICALP.2024.154), ICALP 2024, LIPIcs 297, article 154, §2 (connectedness), §3.2, Theorem 9, p. 154:9, and Lemmas 10–11, pp. 154:12–154:13.
