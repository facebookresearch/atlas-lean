# The hide-or-run game has no Nash equilibrium

Let $\mathcal{G}_1$ be the concurrent terminal-reward game, in the sense of [concurrent limit-average games](concurrent-limit-average-games-and-their-nash-eq.md), played by players $1$ and $2$ who each have the actions $a$ and $b$, with an initial state $s_1$ and two terminal states $\ell$ (left) and $r$ (right). It is a terminal-reward form of the game hide-or-run of de Alfaro, Henzinger and Kupferman (*Theoretical Computer Science* 386(3), 2007, §1, Figure 2), in which the actions $a$ and $b$ are hiding and waiting, respectively running and throwing. In $s_1$ the transitions are $\delta(s_1, (a, a)) = s_1$, $\delta(s_1, (a, b)) = \delta(s_1, (b, a)) = r$ and $\delta(s_1, (b, b)) = \ell$, where the action profile $(x, y)$ consists of the action $x$ of player $1$ and the action $y$ of player $2$. The rewards are $1$ for player $1$ and $-1$ for player $2$ at $r$, and $-1$ for player $1$ and $1$ for player $2$ at $\ell$; the reward is $0$ at $s_1$ and a play that never enters a terminal state pays $0$.

The game is zero-sum: player $1$ can obtain a payoff arbitrarily close to $1$ but has no strategy that guarantees $1$, so, unlike for turn-based games, there is no optimal strategy and no Nash equilibrium. For a strategy $\sigma$ and a history $h$ ending in $s_1$, $\sigma(b \mid h)$ is the probability that $\sigma$ chooses $b$ after $h$, and $(s_1 (a,a))^k s_1$ is the history of $k$ rounds of $(a,a)$.

**Theorem.** $(\mathcal{G}_1, s_1)$ has no Nash equilibrium in randomized strategies.

## Proof

First note that, for each $\varepsilon > 0$, player $1$ can ensure a payoff of $1 - 2\varepsilon$ by the stationary strategy that selects action $b$ with probability $\varepsilon$. Hence every Nash equilibrium $(\sigma, \tau)$ of $(\mathcal{G}_1, s_1)$ must have payoff $(1, -1)$. Now distinguish whether $\sigma(b \mid (s_1 (a,a))^k s_1) = 0$ for all $k \in \mathbb{N}$ or not.

In the first case there must exist $k \in \mathbb{N}$ such that $\tau(b \mid (s_1 (a,a))^k s_1) > 0$, since otherwise $(\sigma, \tau)$ would not have payoff $(1, -1)$. But then player $2$ can improve her payoff by always playing action $a$ with probability $1$, a contradiction. In the second case consider the least $k$ such that $p := \sigma(b \mid (s_1 (a,a))^k s_1) > 0$. By choosing action $b$ with probability $1$ for the history $(s_1 (a,a))^k s_1$ and action $a$ with probability $1$ for all other histories, player $2$ can ensure payoff $2p-1>-1$, again a contradiction. (The source writes "payoff $p$"; with the rewards of its Figure 1 this deviation pays $2p-1$.) $\square$

## Depends on

- [Concurrent limit-average games and their Nash equilibria](concurrent-limit-average-games-and-their-nash-eq.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in *CONCUR 2011 – Concurrency Theory*, Lecture Notes in Computer Science 6901, pp. 482–496, Springer, 2011, doi:10.1007/978-3-642-23217-6_32; Section 3 of the version arXiv:1109.6220v1, Example 1 and Figure 1 (p. 7), where the game is attributed to L. de Alfaro, T. A. Henzinger and O. Kupferman, "Concurrent reachability games", *Theoretical Computer Science* 386(3):188–217, 2007. The game is as drawn in Figure 1; the attribution is the source's.
