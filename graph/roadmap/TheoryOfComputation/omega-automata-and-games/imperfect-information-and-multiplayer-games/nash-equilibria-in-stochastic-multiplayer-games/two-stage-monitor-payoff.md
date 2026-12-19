# Two-stage payoff accounting in the counter gadgets

The proof of the counter-update lemma compares the wins of an active monitor during two successive stages with its wins after the next stage of the same parity. Fix a safe profile in the ten-player simulation game in which player $0$ wins almost surely. For a counter $j\in\{1,2\}$ and stage $n$, the monitor in this comparison is $A_j^{n\bmod 2}$.

The proof obligation is to specify the probability space and conditioning for this two-stage contribution, relate it to the monitor's continuation payoff at stage $n+2$, and evaluate it from the counter gadgets for increment, decrement, zero test and an instruction on the other counter. These are the two steps used in the proof of Lemma 4.10.

## Depends on

- [The ten-player game for a two-counter machine](two-counter-simulation-game.md)
- [Safety, stage histories and conditional monitor payoffs](safe-profile-stability.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=28), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, Figure 8 (p. 28) and the claim and proof following equation (4.1) (p. 29).
