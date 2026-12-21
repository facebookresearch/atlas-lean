# Winning with a history-dependent strategy

Let $G$ be a parity game, $p$ a player,
$v$ a starting position and $W$ a condition on infinite sequences of positions. A strategy
$\sigma$ assigns to each finite list of past positions a positional strategy for $p$ in $G$.
At step $i$ of a play $\pi$, the list consists of the first $i$ positions in order, excluding
$\pi_i$; at step zero it is empty. If $p$ owns $\pi_i$, the assigned positional strategy
chooses the successor of $\pi_i$. The strategy $\sigma$ wins from $v$ for $W$ if every play
from $v$ that follows these choices satisfies $W$.
