# The limit set of a cellular automaton

Let $F$ be a one-dimensional cellular automaton over a finite alphabet $B$. Its global map acts on the bi-infinite configurations $B^{\mathbb Z}$. The *limit set* of $F$ is

$$
\Omega_F=\bigcap_{j\geq 0} F^j(B^{\mathbb Z}).
$$

Thus a configuration belongs to $\Omega_F$ if it can be reached arbitrarily late; the starting configuration may depend on the time. The limit set is the whole configuration space exactly when $F$ is surjective.

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None beyond the definition.

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 443, Definition 1.3 and the following paragraph.
