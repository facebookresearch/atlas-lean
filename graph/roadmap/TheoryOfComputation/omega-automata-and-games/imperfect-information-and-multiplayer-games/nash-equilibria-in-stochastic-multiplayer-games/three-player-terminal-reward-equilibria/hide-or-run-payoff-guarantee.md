# Player 0 can guarantee a payoff arbitrarily close to one in hide-or-run

At the initial state of the two-player hide-or-run game, player $0$ chooses hide or run, and
player $1$ simultaneously chooses wait or shoot. Hiding against a wait returns to the initial
state. Running against a shot gives player $0$ reward $-1$; the other two action pairs give
player $0$ reward $1$. Each of those three action pairs ends play at a terminal state where
player $1$ gets the opposite reward. Both players receive zero if the initial state is never left.

For every real $\varepsilon>0$ there exists a strategy for player $0$ such that, for every
strategy of player $1$, player $0$'s expected reward from the initial state is at least
$1-\varepsilon$. The players randomize independently and may condition their action
distributions on the whole history of visited states.

## Depends on

- [Concurrent terminal-reward games with state-based strategies](../concurrent-terminal-reward-games-with-state-based.md)
- [Expected terminal reward](../concurrent-terminal-reward-game-model/expected-payoff.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §3.4, Figure 4(a) and the remark following Lemma 10 (p. 357).
- The same authors, [*Mixed Nash Equilibria in Concurrent Games*](https://people.irisa.fr/Nicolas.Markey/PDF/MyPapers/fsttcs2014-BMS-long.pdf), research report LSV-14-11, version 2 (April 2018), Appendix A.4, proofs of Lemmas 9 and 10 (pp. 14–15).
