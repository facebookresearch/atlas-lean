# The ten-player game for a two-counter machine

Let $M$ be a finite deterministic two-counter machine with initial state $q_0$ and both counters initially zero. A state halts, increments one counter, or branches on whether one counter is zero, decrementing it on the nonzero branch. As in the construction of Ummels and Wojtczak, the target of a zero branch has at most one outgoing transition. The associated simple stochastic multiplayer game has players $0,1$ and eight monitors $A_j^t,B_j^t$, one pair for each counter $j\in\{1,2\}$ and parity $t\in\{0,1\}$. Each player's objective is to reach a terminal vertex that lists that player as a winner.

A stage $S_{\gamma,q}^t$ records the last instruction $\gamma$, the current state $q$ and the parity $t$. The initial stage is $S_{\mathrm{init},q_0}^0$. Its entry vertex, like the entry of every stage, belongs to $A_1^t$. In order, $A_1^t,A_2^t,B_1^t,B_2^t$ choose whether to continue or quit. If an $A$ monitor quits, both $A_1^t,A_2^t$ win with probability $1/3$, and otherwise nobody wins. If a $B$ monitor quits, both $B_1^t,B_2^t$ win with probability $1/6$, and otherwise nobody wins. Either quit ends the simulation; neither player $0$ nor player $1$ wins.

If nobody quits, chance selects the counter gadget $C_{\gamma,j}^t$ with probability $1/4$ for each $j$, or the instruction gadget $I_q^t$ with probability $1/2$. In $I_q^t$, a halting state is terminal with no winners. At an increment state player $1$ has only the prescribed transition; at a test state player $1$ chooses between the zero and decrement transitions. A transition $(q,\gamma',q')$ leads to $S_{\gamma',q'}^{1-t}$.

**Counter gadget.** Fix $j,t$ and abbreviate $A=A_j^t$, $B=B_j^t$, $A'=A_j^{1-t}$ and $B'=B_j^{1-t}$. Unless $\gamma$ is $\mathrm{init}$ or $\mathrm{zero}(j)$, player $0$ chooses between entering the gray vertex and tossing a fair coin. The coin either returns to that choice or terminates with winners $0,A,B'$. For $\mathrm{init}$ and $\mathrm{zero}(j)$ the gadget starts at the gray vertex instead. At the gray vertex a fair coin either reaches the first terminal below or goes to a second fair coin, which chooses between the second and third terminals. The entries give the complete sets of winners.

| Last instruction $\gamma$ | First terminal | Second terminal | Third terminal |
| --- | --- | --- | --- |
| $\mathrm{init}$ or $\mathrm{zero}(j)$ | $0,1,A,A'$ | $0,1,A,B'$ | $0,1,B,B'$ |
| $\mathrm{inc}(j)$ | $0,A,A'$ | $0,A,A'$ | $0,B,A'$ |
| $\mathrm{dec}(j)$ | $0,A,B'$ | $0,A,A'$ | $0,B,B'$ |
| Instruction on the other counter | $0,A,A'$ | $0,A,B'$ | $0,B,B'$ |

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Simple stochastic multiplayer games and their objectives](stochastic-multiplayer-games-and-the-constrained.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=27), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, pp. 26–28, construction for Theorem 4.9, especially Figure 8. Section 2.2 specifies equal probabilities for unlabeled chance edges.
