# Opposite limit-set witnesses with a common quiescent state

Let $B=\{0,1\}$. Fix a property $\mathcal P$ of subsets of $B^{\mathbb Z}$ that holds for the limit set of at least one nonsurjective one-dimensional cellular automaton on $B$ and fails for the limit set of another. There are two nonsurjective cellular automata $G_0,G_1$ on $B$ and a state $q\in B$ quiescent for both, such that

$$
\Omega_{G_0}\in\mathcal P,\qquad \Omega_{G_1}\notin\mathcal P.
$$

Guillon and Richard take a nonsurjective automaton with both states quiescent (a minimum automaton). They choose a nonsurjective automaton on the opposite side of $\mathcal P$ and square it: its limit set stays the same and its square has a quiescent state.

## Depends on

- [The limit set of a cellular automaton](limit-set-of-a-cellular-automaton.md)
- [Quiescent states and configurations](../finite-periodic-and-garden-of-eden-configurations.md)

## Proof depends on

- [A nonsurjective binary automaton with two quiescent states](two-quiescent-states-without-surjectivity.md)
- [Positive iterates preserve the limit set](positive-iterates-preserve-the-limit-set.md)
- [A binary cellular automaton has a quiescent state after squaring](quiescent-state-of-a-binary-square.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 448, Lemma 4.1 and its proof (which chooses nonsurjective witnesses).
