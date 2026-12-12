# The firing squad used in the binary simulation

Kari's firing squad, in the form used by Guillon and Richard, supplies a one-dimensional cellular automaton $S$ over a finite alphabet $B$ with a spreading state $\kappa$ and a firing state $\gamma$.

## Expansion

A construction of $S$ must satisfy both clauses of Proposition 2.1:

- For each integer $J\geq 0$, some $z\in B^{\mathbb Z}$ has $S^J(z)$ uniformly equal to $\gamma$, with $(S^j(z))_i\ne\gamma$ for every $i\in\mathbb Z$ and every $0\le j<J$.
- If $x\in\Omega_S$ and $x_0=\gamma$, then $x\in\{\kappa,\gamma\}^{\mathbb Z}$.

## Depends on

- [Spreading states of a cellular automaton](spreading-states.md)
- [The limit set of a cellular automaton](limit-set-of-a-cellular-automaton.md)

## Proof depends on

The firing-squad construction is the subject of this expansion.

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 444, Proposition 2.1, attributed there to Jarkko Kari, *Rice's Theorem for the Limit Sets of Cellular Automata*, Theoretical Computer Science 127 (1994), 229–254.
