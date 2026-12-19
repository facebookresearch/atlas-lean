# Batched Flipper wins give single-flip wins

Fix $r\in\mathbb N$ and a function $g:\mathbb N\to\mathbb N$ with $g(i)\ge 1$ for every $i\ge 1$, and let $G$ be a nonempty simple undirected graph. If Flipper has a strategy that wins [the batched Flipper game](batched-flipper-game.md) of radius $r$ with budget $g$ on $G$ within $m$ rounds, then Flipper has a strategy that wins [the Flipper game](radius-flipper-game.md) of radius $r$ on $G$ within $\sum_{i=1}^{m} g(i)$ rounds.

## Depends on

- [The batched Flipper game](batched-flipper-game.md)
- [The Flipper game at fixed radius](radius-flipper-game.md)

## Proof depends on

- [Atomic flips](atomic-flips.md)

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, “Variants,” item “Batched flipping,” p. 128:8. The source refers to its full version, the same authors' arXiv:2301.13735 (not read; unverified), for formal proofs of the equivalence of the variants (p. 128:9).
