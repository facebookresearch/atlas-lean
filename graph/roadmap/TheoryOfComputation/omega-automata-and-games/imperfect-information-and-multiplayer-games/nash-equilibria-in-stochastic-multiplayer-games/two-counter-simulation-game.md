# The game simulating a two-counter machine

From a deterministic two-counter machine in which the target state of every zero test has at most one outgoing transition, a simple stochastic multiplayer game with ten players is built from gadgets, one for each state, instruction, counter and parity: players 0 and 1 build up a computation of the machine, and eight further players monitor the counter values.

Let $\mathcal M = (Q, q_0, \delta)$ be a deterministic [two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) over the instructions $\Gamma = \{\mathrm{inc}(j), \mathrm{dec}(j), \mathrm{zero}(j) : j = 1, 2\}$ in which no two zero tests come in a row: whenever $(q, \mathrm{zero}(j), q') \in \delta$, the state $q'$ has at most one outgoing transition. Write $\delta(q)$ for the set of pairs $(\gamma, q')$ with $(q, \gamma, q') \in \delta$, and let $\Gamma' = \Gamma \cup \{\mathrm{init}\}$. The *simulation game* $(\mathcal G_{\mathcal M}, v_0)$ is the initialised [simple stochastic multiplayer game](stochastic-multiplayer-games-and-the-constrained.md) played by the ten players $0$, $1$, $A^t_j$ and $B^t_j$ for $j \in \{1, 2\}$ and $t \in \{0, 1\}$, whose vertices are those of the gadgets below, one gadget $S^t_{\gamma, q}$ and $I^t_q$ for each $q \in Q$, $\gamma \in \Gamma'$ and $t \in \{0, 1\}$, and one gadget $C^t_{\gamma, j}$ for each $\gamma \in \Gamma'$, $j \in \{1, 2\}$ and $t \in \{0, 1\}$. Each terminal vertex is won exactly by the players listed for it (a terminal for which none is listed is won by no player), a stochastic vertex for which no probabilities are given moves to each of its successors with equal probability, and the initial vertex is $v_0 = v^0_{\mathrm{init}, q_0}$.

- $S^t_{\gamma, q}$ is a path of four vertices, controlled in this order by $A^t_1$, $A^t_2$, $B^t_1$ and $B^t_2$; the first one is $v^t_{\gamma, q}$. The vertices of $A^t_1$ and $A^t_2$ also have an edge to a common stochastic vertex that moves with probability $1/3$ to a terminal won by $A^t_1$ and $A^t_2$ and with probability $2/3$ to a terminal won by no player. The vertices of $B^t_1$ and $B^t_2$ also have an edge to a common stochastic vertex that moves with probability $1/6$ to a terminal won by $B^t_1$ and $B^t_2$ and with probability $5/6$ to a terminal won by no player. The vertex of $B^t_2$ continues to a stochastic vertex that moves with probability $1/4$ to $C^t_{\gamma, 1}$, with probability $1/4$ to $C^t_{\gamma, 2}$ and with probability $1/2$ to $I^t_q$.
- $I^t_q$ is a vertex of player 1 with the single successor $v^{1-t}_{\mathrm{inc}(j), q'}$ if $\delta(q) = \{(\mathrm{inc}(j), q')\}$, a vertex of player 1 with the two successors $v^{1-t}_{\mathrm{zero}(j), q_1}$ and $v^{1-t}_{\mathrm{dec}(j), q_2}$ if $\delta(q) = \{(\mathrm{zero}(j), q_1), (\mathrm{dec}(j), q_2)\}$, and a terminal won by no player if $\delta(q) = \emptyset$.
- $C^t_{\gamma, j}$ for $\gamma \in \{\mathrm{init}, \mathrm{zero}(j)\}$ consists of a *grey* stochastic vertex, which moves to a terminal won by $0$, $1$, $A^t_j$ and $A^{1-t}_j$ and to a second stochastic vertex; the latter moves to a terminal won by $0$, $1$, $A^t_j$ and $B^{1-t}_j$ and to a terminal won by $0$, $1$, $B^t_j$ and $B^{1-t}_j$.
- $C^t_{\gamma, j}$ for every other $\gamma \in \Gamma'$ starts at a vertex $u$ of player 0 with two successors. The first is a stochastic vertex that moves back to $u$ and to a terminal won by $0$, $A^t_j$ and $B^{1-t}_j$. The second is a *grey* stochastic vertex that moves to a terminal $T_1$ and to a second stochastic vertex, which moves to terminals $T_2$ and $T_3$. The players winning at $T_1$, $T_2$ and $T_3$ are
  - $0, A^t_j, A^{1-t}_j$ at $T_1$, $0, A^t_j, B^{1-t}_j$ at $T_2$ and $0, B^t_j, B^{1-t}_j$ at $T_3$ when $\gamma$ is an instruction on the other counter;
  - $0, A^t_j, A^{1-t}_j$ at $T_1$, $0, A^t_j, A^{1-t}_j$ at $T_2$ and $0, B^t_j, A^{1-t}_j$ at $T_3$ when $\gamma = \mathrm{inc}(j)$;
  - $0, A^t_j, B^{1-t}_j$ at $T_1$, $0, A^t_j, A^{1-t}_j$ at $T_2$ and $0, B^t_j, B^{1-t}_j$ at $T_3$ when $\gamma = \mathrm{dec}(j)$.

## Depends on

- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011); read as arXiv:1109.4017v2, <https://arxiv.org/abs/1109.4017v2>, which is the published version: the conventions for drawing games (Section 2.2, p. 7) and the game built for Theorem 4.9, with the gadgets of Figure 8 (Section 4.3, pp. 27–28).
