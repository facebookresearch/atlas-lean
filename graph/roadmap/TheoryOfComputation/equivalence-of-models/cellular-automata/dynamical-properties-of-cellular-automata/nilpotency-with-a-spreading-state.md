# Undecidability of nilpotency with a spreading state

Given a one-dimensional cellular automaton $N$ on a finite alphabet $A$ with a spreading state $\theta$, it is undecidable whether $N$ is nilpotent: whether some positive iterate of its global map sends every configuration in $A^{\mathbb Z}$ to the same configuration. The input alphabet is not fixed to two states.

Guillon and Richard use the restriction on the automata **produced** by Kari's tiling reduction: they all have a spreading state. Undecidability for unrestricted inputs alone is not the premise of their reduction.

## Depends on

- [Spreading states of a cellular automaton](spreading-states.md)
- [Nilpotency of a cellular automaton](../is-nilpotent.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem for NW-deterministic tile sets is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-for-nw-deterministic-tile-sets.md)
- [Kari's one-dimensional tiling construction for nilpotency](../nilpotency-of-cellular-automata-is-undecidable.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 444, Theorem 2.2 and the paragraph preceding it, citing Jarkko Kari, *The Nilpotency Problem of One-Dimensional Cellular Automata*, SIAM Journal on Computing 21 (1992), 571–586.
