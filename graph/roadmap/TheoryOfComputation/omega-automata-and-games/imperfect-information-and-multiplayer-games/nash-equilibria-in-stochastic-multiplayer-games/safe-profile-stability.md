# Stability of a safe profile in the two-counter game

In the ten-player game that simulates a two-counter machine, a profile is *safe* if player $1$ chooses a single successor with probability one after every positive-probability history ending at a choice in an instruction gadget. There is no restriction on player $1$ at histories inconsistent with the profile.

Fix a safe profile in which player $0$ wins with probability one. Write $h_0,h_1,\ldots$ for the successive positive-probability histories ending at stage entries, with $h_0$ the initial vertex. These histories form one increasing sequence under the prefix order. At $h_n$ the active monitors for counter $j\in\{1,2\}$ are $A_j^t,B_j^t$ with $t=n\bmod 2$. Let $a_j^n,b_j^n$ be their respective probabilities of winning, conditional on the play beginning with $h_n$.

The profile is *stable* if $a_j^n=1/3$ for both counters and every $n\geq 0$. Equivalently, $b_j^n=1/6$ for both counters and every $n$: the two conditional winning probabilities sum to $1/2$.

## Depends on

- [The ten-player game for a two-counter machine](two-counter-simulation-game.md)
- [Strategy profiles and their induced probabilities](stochastic-multiplayer-games-and-the-constrained.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=27), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, p. 27, definitions of safety, stage histories, conditional winning probabilities and stability preceding Figure 8.
