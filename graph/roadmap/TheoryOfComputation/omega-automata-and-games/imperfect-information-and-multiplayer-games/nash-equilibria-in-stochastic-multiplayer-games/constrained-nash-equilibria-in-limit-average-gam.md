# Constrained Nash equilibria in limit-average games are not recursively enumerable

Whether a limit-average game has a Nash equilibrium in randomized strategies with payoff between given thresholds is not
recursively enumerable, even for turn-based terminal-reward games with fourteen players.

**Theorem.** The problem NE of [concurrent limit-average games](concurrent-limit-average-games-and-their-nash-eq.md),
which asks for a Nash equilibrium in randomized strategies with payoff between thresholds $\vec{x}$ and $\vec{y}$, is not
recursively enumerable, even when restricted to turn-based terminal-reward games with $14$ players. In particular it is
undecidable.

The number of players is fixed at $14$. Turn-based games always have a Nash equilibrium, so the hardness comes from the
constraint on the payoff. Restricting to equilibria in pure strategies makes the problem decidable: PureNE is NP-complete, and
the problems for positional and for stationary equilibria are decidable as well (NP-complete and in PSPACE). Since in a
terminal-reward game the limit-average payoff is the reward of the terminal state reached, the result also holds for the
total-reward criterion.

## Proof

The reduction first normalizes the machine: the source assumes without loss of generality that no zero test is followed by another zero test, that is, $|q'\Delta| \le 1$ whenever $(q, \mathrm{zero}(j), q') \in \Delta$. One computable transformation that achieves this and keeps the computation infinite exactly when the original is (derived here) replaces every transition $(q, \mathrm{zero}(j), q')$ with $|q'\Delta| = 2$ by $(q, \mathrm{zero}(j), p)$, with new states $p, p', h$ and $p\Delta = \{(\mathrm{inc}(j), p')\}$, $p'\Delta = \{(\mathrm{zero}(j), h), (\mathrm{dec}(j), q')\}$ and $h\Delta = \emptyset$: after the zero test counter $j$ is $0$, so it is $1$ at $p'$, the transition to $h$ is never enabled, and the counters at $q'$ are unchanged. The reduction then maps the normalized machine $\mathcal{M}$ to [the game of $\mathcal{M}$](the-game-of-a-two-counter-machine.md), which is computable from $\mathcal{M}$. It is a many-one reduction from the non-halting problem, which is [not recursively enumerable](the-non-halting-problem-for-deterministic-two-counter-ma.md), to the existence of a Nash equilibrium in which player $0$ receives expected payoff at least $0$: the computation of $\mathcal{M}$ is infinite if and only if the game has such a Nash equilibrium. Since $0$ is the maximum reward of player $0$, such an equilibrium gives her expected payoff exactly $0$.

($\Rightarrow$) If the computation $\rho = \rho(0)\rho(1)\cdots$ of $\mathcal{M}$ is infinite, player $0$'s strategy, after a history compatible with $\rho$ that ends in the state controlled by player $0$ in a counter gadget $C^t_{\gamma,j}$ after exactly $n > 0$ visits to a state of the form $s^t_{\gamma',q}$ or $s^{1-t}_{\gamma',q}$, plays to the grey terminal state with probability $2^{-i}$, where $i$ is the value of counter $j$ in $\rho(n-1)$, and plays to both successors with probability $\tfrac12$ inside $S^t_{\gamma,q}$. At other histories player $0$ completes the strategy arbitrarily with legal moves. Player $1$ plays the pure strategy that, in $I^t_q$ with $q\Delta = \{(\mathrm{zero}(j), q_1), (\mathrm{dec}(j), q_2)\}$, goes to the zero test if counter $j$ of $\rho(n-1)$ is zero and to the decrement otherwise. Every other player quits exactly after histories not compatible with $\rho$. The resulting profile is safe, gives player $0$ the payoff $0$ and is stable by the [lemma on the counter recurrence](stable-safe-profiles-follow-the-counter-recurrence.md); no player can profit from deviating: player $0$ because $0$ is her maximum reward; player $1$ because a deviation makes $A^0_1$ or $A^1_1$ quit, which gives player $1$ payoff $0$ after the deviating history; the players $A^t_j$ and $B^t_j$ because stability gives them $a^n_j = b^n_j = 1$, their reward for quitting; and the players $D^t$, $D^{1-t}$, $E_1$ and $E_2$ because their expected payoffs equal what they get by quitting.

($\Leftarrow$) If $\sigma$ is a Nash equilibrium with expected payoff at least $0$ for player $0$, then it is [safe](nash-equilibria-with-payoff-zero-for-player-0-are-safe.md), and it is stable because otherwise $A^{n \bmod 2}_j$ or $B^{n \bmod 2}_j$ could improve her payoff by quitting after the history $x_n s_n$. By the lemma on the counter recurrence, $c^{n+1}_j$ is obtained from $c^n_j$ by (1), and since $c^0_j = 1$ every $c^n_j$ has the form $2^{-i^n_j}$ with $i^n_j \in \mathbb{N}$. Then $\rho(n) = (q_n, i^n_1, i^n_2)$ is the computation of $\mathcal{M}$: $\rho(0) = (q_0, 0, 0)$, and $\rho(n) \vdash \rho(n+1)$ follows from (1) and the shape of the gadgets $I^t_q$ for each of the three kinds of states $q$, so the computation is infinite.

## Depends on

- [Concurrent limit-average games and their Nash equilibria](concurrent-limit-average-games-and-their-nash-eq.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The non-halting problem for deterministic two-counter machines is not recursively enumerable](the-non-halting-problem-for-deterministic-two-counter-ma.md)
- [The game of a two-counter machine](the-game-of-a-two-counter-machine.md)
- [Nash equilibria with payoff $0$ for player $0$ in the game of a two-counter machine are safe](nash-equilibria-with-payoff-zero-for-player-0-are-safe.md)
- [Stable safe strategy profiles of the game of a two-counter machine follow the counter recurrence](stable-safe-profiles-follow-the-counter-recurrence.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1 (Theorem 25 with its proof, pp. 27–28), and the summary of results in Section 1.
