# Synthesis for Petri games with at most four players is in NEXP

The synthesis problem lies in NP for Petri games with two players and in NEXP for Petri games with three or four players.

**Theorem.** The synthesis problem for $2$-player [Petri games](petri-games-and-winning-strategies.md) is in [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md), and the synthesis problems for $3$-player and for $4$-player Petri games are in [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Partial repetition cuts are imitable](partial-repetition-cuts-are-imitable.md)

## Expansion

The source's proof is on pp. 124–125. A good expansion adds pages for: a maximally repeated winning strategy exists whenever a winning strategy does; *winning prefixes*, the branching processes below some winning strategy, and for each number of players a bound on how large a winning prefix must be for a winning strategy to be obtained from it by repeating futures of imitable cuts, $O(T^2)$ for two players, $O(2^{T^4})$ for three and $O(2^{6T^2})$ for four, where $T$ counts the transitions in the game; and the check that a guessed prefix of that size is winning.

This outline has an open gap. Besides [partial repetition cuts](partial-repetition-cuts-are-imitable.md), its imitable cuts include synchronisation equivalent cuts, and with the definitions used here these [need not be imitable](synchronisation-equivalent-cuts-are-imitable.md). To close the gap, one needs an equivalence of last known cuts that does make them imitable, and the bounds above for that equivalence. The gap concerns this outline; it does not show that the theorem or the source's proof is wrong.

The pages on cuts assume that every transition produces at least one place, and one more page is needed for the reduction to this case. Give every transition that produces nothing its own new environment place, in no bad marking, as its only product. Leaving out all firings of such transitions from a firing sequence of the old game gives a firing sequence again, whose last marking also contains the presets of the firings left out. As the old net is safe, these presets are disjoint and none of these transitions fires twice, so the new net is safe; as presets are nonempty, the new game has no more players than the old one. Adding or removing the new places turns winning strategies for one game into winning strategies for the other.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: winning prefixes, Theorem 3.4 and its proof (§3, pp. 124–125). <https://arxiv.org/abs/2310.01000v1>
