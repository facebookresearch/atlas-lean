# Games of partial observation reduce to games with interaction separation

There is a map $G \mapsto G'$ that sends each [partial-observation stochastic game](partial-observation-stochastic-games-and-qualita.md) $G$, with state set $S$, to a partial-observation stochastic game $G'$ with [interaction separation](interaction-separation.md) whose set of action states is $S$, such that the map is [threshold-preserving](threshold-preserving-reductions.md) and:

1. if $G$ is [turn-based](plays-strategies-and-winning/turn-based.md), then so is $G'$;
2. if $G$ gives player $1$ [complete observation](plays-strategies-and-winning/complete-observation.md), then so does $G'$, and likewise for [player 2](plays-strategies-and-winning/complete-observation-2.md).

The map is computable when games are encoded as natural numbers by a structural encoding, one that lists the states, actions, observations and transition probabilities, is primitive recursive and has primitive recursive decoding: some multi-stack machine [sends the code of $G$ to the code of $G'$](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md). The source fixes no encoding; the page assumes one of this kind.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Interaction separation in games of partial observation](interaction-separation.md)
- [Threshold-preserving reductions between games of partial observation](threshold-preserving-reductions.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Complete observation for player 1](plays-strategies-and-winning/complete-observation.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003 (not read; unverified); read in arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §3.1, Theorem 2 with the construction before it (p. 10), for the notions of p. 9.
