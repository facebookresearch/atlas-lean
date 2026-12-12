# Infinite outcomes for deviations in the guarded reachability reduction

The careful synthesis test uses the unique compatible infinite play of every strategy profile. In particular, the test changes one player's entire strategy and evaluates the resulting profile, not just the proposed equilibrium play.

The obligation is to justify applying that test to the two-resource game when the input automaton has a non-target location with no outgoing transition. An expansion should account for deviations reaching such a location: give a source-backed treatment under which the profiles needed by the reduction have unique infinite outcomes and both directions of the reachability equivalence are preserved. The obligation does not prescribe an extra edge, a payoff for a finite path, or an exclusion of deviations.

## Depends on

- [Careful cooperative rational synthesis with common resources](careful-cooperative-rational-synthesis-with-comm.md)
- [The two-resource game of a guarded counter automaton](two-resource-guard-game.md)

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §2.1, pp. 5–6 (edge relation, histories, strategies, and the unique outcome of a profile), §§2.2–2.4, pp. 6–7 (payoffs and unilateral deviations), and §3.2, pp. 8–10 (the edge construction and Proposition 4).
