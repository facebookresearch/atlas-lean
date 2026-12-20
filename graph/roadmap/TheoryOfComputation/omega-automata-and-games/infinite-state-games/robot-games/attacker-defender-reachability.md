# Winning an Attacker–Defender reachability game

An arena is a set $X$ of positions with an initial position $x_0$, a target $y$, and two sets of moves: $V$ for Defender and $U$ for Attacker. Each move $m$ acts at every position $x$, giving a position $x\cdot m$. Both players see the current position.

Defender moves first in every round. After Defender applies $v$ at $x$, Attacker uses a strategy $s:X\to U$ to choose the reply $s(x\cdot v)$. The strategy wins if, for every play following it, $y$ occurs after a positive number of individual moves. An occurrence immediately after either player's move counts; the starting position alone does not, even when $x_0=y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §2, “Games”.
