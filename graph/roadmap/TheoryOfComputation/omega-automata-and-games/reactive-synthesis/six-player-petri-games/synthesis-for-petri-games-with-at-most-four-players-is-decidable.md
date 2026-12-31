# Synthesis for Petri games with at most four players is decidable

For Petri games with a global safety condition, synthesis is NP-complete with two players and in NEXP with three or four players, so it is decidable with at most four players.

**Theorem.** For [Petri games](petri-games-and-winning-strategies.md), whose safety condition is global, the synthesis problem is [NP-complete](../../../complexity-classes/mahaney-s-theorem/npcomplete.md) for $2$-player Petri games and lies in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md) for $3$-player and $4$-player Petri games. In particular, synthesis is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) for Petri games with a global safety condition and at most four players.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [3-SAT reduces to synthesis for two-player Petri games](three-sat-reduces-to-two-player-petri-games.md) (NP-hardness, with the next two)
- [3-SAT WITH BOUNDED OCCURRENCES is NP-complete](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-sat-with-bounded-occurrences/bounded-occurrence-three-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
- [Synthesis for Petri games with at most four players is in NEXP](petri-games-with-at-most-four-players-are-in-nexp.md) (membership)

## Expansion

A good expansion adds a page for: every decision problem in NEXP, in particular every one in NP, is decidable by a multi-stack machine, applied to an encoding of Petri games.

Membership in NP and NEXP rests on [Synthesis for Petri games with at most four players is in NEXP](petri-games-with-at-most-four-players-are-in-nexp.md), whose proof outline has an open gap, described there.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Lemma 3.1 (§3, p. 120); Theorem 3.4 (§3, p. 124). <https://arxiv.org/abs/2310.01000v1>
