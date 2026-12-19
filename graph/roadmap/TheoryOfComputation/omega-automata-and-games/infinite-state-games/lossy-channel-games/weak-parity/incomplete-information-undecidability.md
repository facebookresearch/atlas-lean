# Visible weak parity is undecidable under incomplete information

Given a lossy channel game structure with incomplete information and a visible priority function, no algorithm decides whether player $\exists$ has an observation-consistent winning strategy for weak parity. The strategy must work from the game's initial states against every choice of player $\forall$. On each infinite outcome, the least priority of any state observation along the whole play must be even. The question ranges over all observation-consistent strategies, not just finite-state strategies.

## Depends on

- [Observation-consistent strategies in a lossy channel game](observation-consistent-strategy.md)
- [Winning a visible weak parity objective](visible-weak-parity.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite lossy computations from some initial channel contents](infinite-computation.md)
- [The A-LCS three-rank simulation adapted in Proposition 3](three-rank-simulation.md)

## Expansion

Add the B-LCS transfer used in Dimitrova and Finkbeiner’s Proposition 3 as a proof prerequisite. In this version player $B$ simulates the channel system and may lose messages, while player $A$ follows passively. The transfer must account for the passive controller’s observation-consistent choices and the visibility of the priorities in the incomplete-information game.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), Proposition 3 and its proof idea, pp. 50–51; Theorem 1, second item, p. 51.
