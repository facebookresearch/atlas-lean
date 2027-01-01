# Nash equilibria with payoff $0$ for player $0$ in the game of a two-counter machine are safe

Let $(\mathcal{G}, s_0)$ be [the game of a two-counter machine](the-game-of-a-two-counter-machine.md). A strategy profile $\sigma$ of $\mathcal{G}$ is *safe* if

1. $\sigma_0(xs)$ assigns probability $\tfrac12$ to both outgoing transitions for all histories $xs$ consistent with $\sigma$ and ending in a state $s$ of a gadget $S^t_{\gamma,q}$ that is controlled by player $0$, and
2. $\sigma_1(xs)$ is degenerate for all histories $xs$ consistent with $\sigma$ and ending in a state $s$ controlled by player $1$.

**Lemma.** Let $\sigma$ be a Nash equilibrium of $(\mathcal{G}, s_0)$ in which player $0$ receives expected payoff $0$. Then $\sigma$ is safe.

Every reward of player $0$ is at most $0$, so player $0$ receives expected payoff $0$ exactly when, with probability $1$, the play enters no terminal state at which she receives $-1$ (a quitting state or a halting state $I^t_q$).

## Proof

*Player $0$ plays uniformly inside $S^t_{\gamma,q}$.* Let $xs$ be a history consistent with $\sigma$ that ends in the state $w^t_{\gamma,q}$ controlled by player $0$ with successors $C^t_{\gamma,1}$ and $C^t_{\gamma,2}$. Since the players $E_1$ and $E_2$ can ensure payoff $1$ by quitting, player $0$ has to play to $C^t_{\gamma,1}$ and to $C^t_{\gamma,2}$ with probability $\tfrac12$ each; otherwise $\sigma$ would not be a Nash equilibrium. Now let $xs$ be a history consistent with $\sigma$ that ends in the state $g^t_{\gamma,q}$ controlled by player $0$ and let $p$ be the probability with which player $0$ plays to $I^t_q$. For $i \in \{0, 1\}$ let $d_i$ be the expected payoff of player $D^i$ after the history $xs \cdot I^t_q$; then, for $t = 0$, $p > 0$ and $I^0_q$ is not terminal (otherwise player $D^1$ would receive $0 < 1$ and could improve by quitting), and after $I^0_q$ the play enters a gadget $S^1$ in which $D^1$ can quit for $2$ and $D^0$ for $1$, so that $d_0 \ge 1$ and $d_1 \ge 2$ in equilibrium; moreover $d_0 + d_1 \le 3$ since the rewards of $D^0$ and $D^1$ at every terminal state sum to at most $3$. Hence $d_0 = 1$ and $d_1 = 2$, and the expected payoffs of $D^0$ and $D^1$ after $xs$ are $(1 - p) \cdot 3 + p \cdot d_0 = 3 - 2p$ and $p \cdot d_1 = 2p$. Since $\sigma$ is a Nash equilibrium these are at least $2$ and $1$ respectively, the payoffs the two players get by quitting, so $p = \tfrac12$. The proof for $t = 1$ is analogous.

*Player $1$ plays a degenerate distribution.* Suppose that $xs$ is a history consistent with $\sigma$ ending in a state $I^t_q$ at which $\sigma_1(xs)$ assigns positive probability to two distinct successors. Then $q\Delta = \{(\mathrm{zero}(j), q_1), (\mathrm{dec}(j), q_2)\}$ for some $j$ and $q_1, q_2$. By the assumption that no zero test is followed by another and since player $0$ receives expected payoff $0$, the expected payoff of player $1$ after $xs \cdot s^{1-t}_{\mathrm{zero}(j),q_1}$ is at least $\tfrac14$, while after $xs \cdot s^{1-t}_{\mathrm{dec}(j),q_2}$ it is at most $\tfrac16$. Player $1$ could then improve her payoff by playing to $s^{1-t}_{\mathrm{zero}(j),q_1}$ with probability $1$, contradicting that $\sigma$ is a Nash equilibrium. $\square$

## Depends on

- [The game of a two-counter machine](the-game-of-a-two-counter-machine.md)

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 7 of the version arXiv:1109.6220v1: the definition of a safe strategy profile (p. 23) and Lemma 24 with its proof (pp. 26–27).
