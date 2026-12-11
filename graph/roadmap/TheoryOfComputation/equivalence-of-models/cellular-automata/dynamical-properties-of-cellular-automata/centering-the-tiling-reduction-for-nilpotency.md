# Centering the tiling reduction for nilpotency

Kari's one-dimensional tiling reduction gives a cellular automaton $K$ with neighborhood $(0,1)$ and a state that spreads from either of those two positions. Guillon and Richard use a centered neighborhood: a spreading state must spread from any position read by the local rule.

## Expansion

To use the two-position reduction for the centered convention, construct effectively, from each such $K$, a cellular automaton $N$ with neighborhood $(-1,0,1)$ and a distinguished state $\theta$. The construction must establish both of the following:

- $N$ is nilpotent if and only if $K$ is nilpotent.
- For every neighborhood triple $(a,b,c)$, the local rule of $N$ returns $\theta$ whenever $\theta$ occurs at **any** of the three positions.

## Depends on

- [Spreading states of a cellular automaton](spreading-states.md)
- [Nilpotency of a cellular automaton](../is-nilpotent.md)

## Proof depends on

- [Kari's one-dimensional tiling construction for nilpotency](../nilpotency-of-cellular-automata-is-undecidable.md)

## Sources

- Jarkko Kari, [*Theory of cellular automata: A survey*](https://doi.org/10.1016/j.tcs.2004.11.021), Theoretical Computer Science 334 (2005), §7, Theorem 15, for the tiling reduction. Kari's [lecture 13, Remark 2](https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2026/02/lecture13.pdf) specifies the neighborhood $(0,1)$ and its spreading state.
- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, pp. 443–444, Definition 1.2 and the definition of spreading for the centered rule, and Theorem 2.2 for the target decision problem.
