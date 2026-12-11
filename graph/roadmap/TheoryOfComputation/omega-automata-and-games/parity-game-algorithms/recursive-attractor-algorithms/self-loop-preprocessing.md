# Removing self-loops before solving a parity game

A finite max-parity game without dead ends can be reduced in polynomial time to a game without self-loops, together with vertices already assigned to their winners. For each player, the assigned vertices and that player's winning region in the residual game together give the original winning region.

At a vertex $v$ with a self-loop, compare its owner $P$ with the parity of its priority. If they agree, $P$ wins at $v$ by repeating the loop: assign $v$ and its $P$-attractor to $P$ and remove them. If they disagree and $v$ has another successor, discard just the loop. If they disagree and the loop is the only move, assign $v$ and its opponent's attractor to the opponent of $P$ and remove them. Each attractor is taken in the current game.

## Depends on

- [Parity game](../../parity-games/parity-game.md)
- [Winning region of a parity game](../../parity-games/winning-region.md)
- [Attractor](../../parity-games/attractor.md)

## Proof depends on

- [Characterization of the attractor](../../parity-games/mem-attractor-iff.md)
- [Uniform positional winning strategies on winning regions](../../parity-games/uniform-positional-winning-strategies-on.md)
- [Winning is prefix independent](../../parity-games/won-by-drop-iff.md)

## Sources

- O. Friedmann and M. Lange, [“Solving Parity Games in Practice”](https://doi.org/10.1007/978-3-642-04761-9_15), ATVA 2009, §3.2, “Self-cycle games”.
- J.-C. Kassing, [*The Recursive Algorithm for Parity Games*](https://jckassing.com/files/BA_Kassing.pdf), RWTH Aachen, Chapter 3, “Preprocessing Self-Loops” (the three cases and polynomial preprocessing for Parys's algorithm).
