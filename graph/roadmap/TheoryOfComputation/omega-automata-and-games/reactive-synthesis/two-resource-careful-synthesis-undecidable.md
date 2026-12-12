# Undecidability of careful synthesis with two players and two resources

No algorithm decides whether a finite turn-based game with two players and two common resources has a careful cooperative rational synthesis solution, even when both players' objectives and the global specification are reachability objectives. The resources start at zero, have no upper capacity, and change by binary-encoded integer edge weights. A reachability objective asks that the play visit a designated set of states. The reduction takes the global specification to be Player 1's objective.

As in the definition of careful synthesis, every strategy profile is assumed to have a unique infinite outcome. A solution is a strategy profile whose outcome meets the global specification and keeps both resources nonnegative at every prefix. If a player misses their objective on that outcome, no unilateral change of their strategy, with the other player's strategy fixed, may both achieve their objective and keep both resources nonnegative.

## Proof sketch

The reduction constructs the two-resource game from a guarded two-counter automaton and a target location. By Proposition 4 a solution exists precisely when the automaton can reach the target with both counters zero. A decision procedure for the game would therefore decide the reachability problem ruled out by Lemma 3.

## Depends on

- [Careful cooperative rational synthesis with common resources](careful-cooperative-rational-synthesis-with-comm.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Zero-to-zero reachability in guarded two-counter automata is undecidable](guarded-two-counter-reachability-undecidable.md)
- [Guarded reachability is equivalent to a careful synthesis solution](two-resource-reduction-correctness.md)

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §2.2–2.4, pp. 6–7 (objectives, costs, solution); §3, pp. 8–10 (Lemma 3, construction, Proposition 4 and Theorem 5).
