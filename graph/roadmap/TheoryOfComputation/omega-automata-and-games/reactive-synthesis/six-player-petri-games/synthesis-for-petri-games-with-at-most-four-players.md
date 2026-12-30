# Synthesis for Petri games with at most four players is decidable

For [Petri games](petri-games-and-winning-strategies.md) whose safety condition is global, the synthesis problem is [NP-complete](../../../complexity-classes/mahaney-s-theorem/npcomplete.md) for $2$-player Petri games and lies in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md) for $3$-player and $4$-player Petri games. In particular, synthesis is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) for Petri games with a global safety condition and at most four players.

## Expansion

Pages needed: cuts, futures and last known cuts of branching processes; the cut and glue construction and imitable cuts; partial repetition cuts and Lemma 3.2; maximally repeated strategies; synchronisation segments, synchronisation equivalent cuts and Lemma 3.3; winning prefixes; the 3-SAT reduction of Lemma 3.1; and the bounds of Theorem 3.4.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [3SAT is NP-hard](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Lemma 3.1 with Figure 4 and the remark after it (§3, pp. 120–121); cuts, futures, last known cuts, the cut and glue construction, Definitions 3.1 to 3.4, Lemmas 3.2 and 3.3 and maximally repeated strategies (§3, pp. 121–123); Theorem 3.4 and its proof (§3, pp. 124–125). <https://arxiv.org/abs/2310.01000v1>
