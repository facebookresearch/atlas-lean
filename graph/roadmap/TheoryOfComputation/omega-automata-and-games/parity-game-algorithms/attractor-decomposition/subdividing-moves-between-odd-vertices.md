# Subdividing moves between Odd's vertices

Let $G$ be a finite [parity game](../../parity-games/parity-game.md) with the max-parity
condition. For each move $e=(v,w)$ between two vertices owned by Odd, replace $e$ by
$v \to x_e \to w$. Use a fresh vertex $x_e$ for each such move, owned by Even and with
priority equal to that of $w$. This includes the case $v=w$. Leave all other moves and
the owners and priorities of the original vertices unchanged.

The winning regions on the original vertices are unchanged. Winning positional strategies
correspond under replacement of a choice of $w$ along $e$ by the choice of $x_e$:
the only move at $x_e$ goes to $w$.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Positional strategy in a parity game](../../parity-games/positional-strategy.md)
- [Winning strategy from a position](../../parity-games/wins-from.md)
- [Winning region of a parity game](../../parity-games/winning-region.md)

## Proof depends on

- [Winner of a play in a parity game](../../parity-games/won-by.md)

## Sources

- M. Mnich, H. Röglin and C. Rösner, [*New Deterministic Algorithms for Solving Parity Games*](https://arxiv.org/abs/1512.03246v1), *Discrete Optimization* 30 (2018), 73–95. Numbering of the authors' version: §2 (game and strategy conventions) and §3.1, first step of the proof of Lemma 7, p. 5 (eliminating edges within $V_1$).
