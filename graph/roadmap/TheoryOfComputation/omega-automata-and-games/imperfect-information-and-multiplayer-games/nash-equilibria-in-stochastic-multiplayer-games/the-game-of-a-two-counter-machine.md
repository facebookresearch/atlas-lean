# The game of a two-counter machine

Let $\mathcal{M} = (Q, q_0, \Delta)$ be a [deterministic two-counter machine](the-non-halting-problem-for-deterministic-two-counter-ma.md) in which no zero test is followed by another zero test: if $(q, \mathrm{zero}(j), q') \in \Delta$, then $|q'\Delta| \le 1$. Let $\Gamma' = \Gamma \cup \{\mathrm{init}\}$, where $\Gamma$ is the instruction set of $\mathcal{M}$. The *game of $\mathcal{M}$* is the turn-based terminal-reward game $(\mathcal{G}_\mathcal{M}, s_0)$ of [concurrent limit-average games](concurrent-limit-average-games-and-their-nash-eq.md) that is computed from $\mathcal{M}$ as follows. It has no chance states: every state is controlled by one player, who chooses the successor, so all randomness comes from the players' randomized strategies. Its players are $0$, $1$ and the twelve players $A^t_j, B^t_j, D^t, E_j$ for $j \in \{1, 2\}$ and $t \in \{0, 1\}$, fourteen in all. Player $1$ chooses the transitions of $\mathcal{M}$, player $0$ updates the counters, the players $A^t_j$ and $B^t_j$ make sure that counter $j$ is updated neither too high nor too low, and the players $D^t$ and $E_j$ force player $0$ to randomize in a restricted form.

For each $q \in Q$, $\gamma \in \Gamma'$, $j \in \{1, 2\}$ and $t \in \{0, 1\}$, the game contains three gadgets $S^t_{\gamma,q}$, $I^t_q$ and $C^t_{\gamma,j}$, and its initial state is $s_0 = s^0_{\mathrm{init},q_0}$, the first state of $S^0_{\mathrm{init},q_0}$. Below, a *quitting state* of a player $X$ is a terminal state at which player $0$ receives reward $-1$, $X$ receives the reward stated and every other player receives $0$; rewards not stated at a terminal state are $0$. A play that never reaches a terminal state gives every player the payoff $0$.

**The gadget $S^t_{\gamma,q}$.** Its states form a path $s^t_{\gamma,q} = u_1 \to u_2 \to \cdots \to u_6 \to g^t_{\gamma,q}$. The states $u_1, \dots, u_6$ are controlled by $A^t_1, A^t_2, B^t_1, B^t_2, D^t, D^{1-t}$ in this order, and each of them has a second transition to a quitting state of its controlling player. There the player who quits receives $2$ if it is $D^t$ and $1$ otherwise, player $0$ receives $-1$, and all others receive $0$. The state $g^t_{\gamma,q}$ is controlled by player $0$ and has two transitions, to the state $I^t_q$ and to a state $e_1$ controlled by $E_1$. The state $e_1$ has a transition to a quitting state of $E_1$ with reward $1$ and a transition to a state $e_2$ controlled by $E_2$; the state $e_2$ has a transition to a quitting state of $E_2$ with reward $1$ and a transition to a state $w^t_{\gamma,q}$ controlled by player $0$, whose two transitions lead to the states $C^t_{\gamma,1}$ and $C^t_{\gamma,2}$.

**The gadget $I^t_q$.** The state $I^t_q$ is controlled by player $1$. If $q\Delta = \{(\mathrm{inc}(j), q')\}$, its only transition leads to $s^{1-t}_{\mathrm{inc}(j),q'}$. If $q\Delta = \{(\mathrm{zero}(j), q_1), (\mathrm{dec}(j), q_2)\}$, it has two transitions, to $s^{1-t}_{\mathrm{zero}(j),q_1}$ and to $s^{1-t}_{\mathrm{dec}(j),q_2}$. If $q\Delta = \emptyset$, then $I^t_q$ is a terminal state at which player $0$ receives reward $-1$.

**The gadget $C^t_{\gamma,j}$.** The state $C^t_{\gamma,j}$ is controlled by player $0$. For $\gamma \notin \{\mathrm{init}, \mathrm{zero}(j)\}$ it has two transitions, to a *white* terminal state and to a *grey* terminal state, with the following rewards.

| $\gamma$ | white terminal state | grey terminal state |
| --- | --- | --- |
| $\gamma \notin \{\mathrm{init}, \mathrm{inc}(j), \mathrm{dec}(j), \mathrm{zero}(j)\}$ | $A^t_j: 3$, $B^t_j: 1$, $B^{1-t}_j: 4$, $D^t: 3$, $E_j: 2$ | $A^t_j: 2$, $A^{1-t}_j: 2$, $B^t_j: 2$, $B^{1-t}_j: 2$, $D^t: 3$, $E_j: 2$ |
| $\gamma = \mathrm{inc}(j)$ | as above | $A^t_j: 2$, $A^{1-t}_j: 4$, $B^t_j: 2$, $D^t: 3$, $E_j: 2$ |
| $\gamma = \mathrm{dec}(j)$ | as above | $A^t_j: 2$, $A^{1-t}_j: 1$, $B^t_j: 2$, $B^{1-t}_j: 3$, $D^t: 3$, $E_j: 2$ |

For $\gamma \in \{\mathrm{init}, \mathrm{zero}(j)\}$ the state $C^t_{\gamma,j}$ has a single transition, to a grey terminal state with the rewards $1: 1$, $A^t_j: 2$, $A^{1-t}_j: 2$, $B^t_j: 2$, $B^{1-t}_j: 2$, $D^t: 3$, $E_j: 2$. At every terminal state of $C^t_{\gamma,j}$ and of $C^{1-t}_{\gamma,j}$ the rewards of $A^t_j$ and $B^t_j$ sum up to $4$.

## Depends on

- [The non-halting problem for deterministic two-counter machines is not recursively enumerable](the-non-halting-problem-for-deterministic-two-counter-ma.md)
- [Concurrent limit-average games and their Nash equilibria](concurrent-limit-average-games-and-their-nash-eq.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1, pp. 22–25: the players and gadgets, Figure 9 (p. 24, "Simulating a two-counter machine"), the assumption that no zero test is followed by another, and the remark on the rewards of $A^t_j$ and $B^t_j$ (p. 23). The description of the figure as a path of states, with a quitting state for each controlling player, is a reading of the figure.
