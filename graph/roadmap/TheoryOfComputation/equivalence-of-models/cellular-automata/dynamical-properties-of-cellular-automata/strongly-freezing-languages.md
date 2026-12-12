# Strongly freezing words and languages

Let $B$ be an alphabet, $n\ge1$, and $E\subseteq B^n$. The language $E$ is *strongly freezing* if for every integer $i$ with $1\le i<n$,

$$
E B^i\cap B^i E=\varnothing.
$$

Here juxtaposition denotes concatenation. Two length-$n$ occurrences of words from $E$ cannot overlap at distinct starting positions. A word $u\in B^n$ is strongly freezing when $E=\{u\}$ is strongly freezing. Equivalently, for each $1\le i<n$ the cylinder of configurations with $u$ at position $0$ is disjoint from the cylinder with $u$ at position $i$.

## Depends on

- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)

## Proof depends on

None (definition).

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 442, Definition 1.1.
