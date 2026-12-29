# Weak parity games on lossy channel systems are undecidable

No algorithm decides whether the player with incomplete information wins a weak parity game, or a parity game, on a lossy channel system with an observation-based strategy.

**Theorem (Dimitrova and Finkbeiner).** For [lossy channel games under incomplete information](lossy-channel-games-under-incomplete-information.md):

1. the solving problem for weak parity games is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md);
2. the solving problem for parity games is undecidable.

In both, the input is a lossy channel system that is partially specified, a set of observable channels and a visible priority function.

## Remarks

The source's claims beyond the statement above. The source cites the undecidability, with perfect information, of weak parity games on lossy channel systems in which only one player may lose messages to Abdulla, Bouajjani and d'Orso, whose proof covers the case where the player with the objective loses messages, and it claims that the result transfers to the case where only the opponent loses messages (p. 50). It notes from them that the same construction gives undecidability for Büchi and co-Büchi objectives with perfect information (p. 51). It states that, under incomplete information, Büchi and co-Büchi objectives can be shown undecidable in the same way (Section 4, p. 51). It states that, under incomplete information, the games whose objective is a visible safety or reachability condition are decidable, and that whenever player $\exists$ can win with an observation-based strategy, a finite-state one of that kind can be computed (Theorem 1, p. 51); for these results it gives proof ideas only (Propositions 1 and 2, pp. 49–50).

## Depends on

- [Lossy channel games under incomplete information](lossy-channel-games-under-incomplete-information.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion adds and links pages, each from a source that proves it, for the undecidability of weak parity lossy channel games under incomplete information (Proposition 3, pp. 50–51) and for the step from weak parity games to parity games (p. 51).

## Sources

- Rayna Dimitrova and Bernd Finkbeiner, "Lossy Channel Games under Incomplete Information", in *Proceedings of the 1st International Workshop on Strategic Reasoning (SR 2013)*, Electronic Proceedings in Theoretical Computer Science 112, 2013, pp. 43–51, doi:[10.4204/EPTCS.112.9](https://doi.org/10.4204/EPTCS.112.9); read in arXiv:1303.0790v1 ([arXiv](https://arxiv.org/abs/1303.0790v1)): Section 3, Propositions 1–3 (pp. 49–51) and Theorem 1 (p. 51), and Section 4 (p. 51).
- Parosh Aziz Abdulla, Ahmed Bouajjani and Julien d'Orso, "Monotonic and Downward Closed Games", *Journal of Logic and Computation* 18(1), 2008, pp. 153–169, doi:[10.1093/logcom/exm062](https://doi.org/10.1093/logcom/exm062), for the perfect-information results, as recalled in the paper above (not read; unverified).
