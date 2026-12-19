# Removing the 0-optimality constraint

Let $G$ be a finite deterministic three-player concurrent terminal-reward game with an initial
state, rational terminal rewards and largest terminal reward $1$ for player $0$. There is an
effective construction of a game $G'$ of the same type, with the same three players and with
terminal rewards allowed to be negative, such that

$$
G \text{ has a 0-optimal Nash equilibrium}
\quad\Longleftrightarrow\quad
G' \text{ has a Nash equilibrium}.
$$

Both equilibria are taken from the respective initial states; strategies may randomize and
observe state histories, not actions. The right-hand side imposes no payoff constraint.

## Depends on

- [A 0-optimal Nash equilibrium](zero-optimality.md)
- [Concurrent games with state-based strategies](../concurrent-terminal-reward-games-with-state-based.md)
- [Rational terminal rewards](../concurrent-terminal-reward-game-model/has-rational-rewards.md)

## Proof depends on

- [Nash equilibria after enabled continuations](enabled-continuations.md)
- [The hide-or-run game has no Nash equilibrium](hide-or-run.md)
- [Player 0 can guarantee a payoff arbitrarily close to one](hide-or-run-payoff-guarantee.md)

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §3.4, normalization, Figures 4(a) and 5, Lemma 10 and the following remark (p. 357); §6, application to three players before Corollary 14 (pp. 360–361).
