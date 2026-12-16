# Stochastic game

A stochastic game is a dynamic game whose stage game depends on a state that evolves as a Markov chain controlled by the players' current actions, so today's choices shape both current payoffs and future strategic situations.

**Setting.** A finite player set $N=\{1,\dots,n\}$ with $n\ge 1$, a nonempty finite state space $S$, and for each player $i$ and state $s$ a nonempty finite action set $A^i(s)$; write $A(s)=\prod_{i\in N}A^i(s)$.

**Definition (Stochastic game).** A stochastic game is a tuple $\Gamma=(N,S,(A^i(s))_{i,s},(r^i)_{i\in N},q)$, where $r^i(s,a)\in\mathbb{R}$ is the stage payoff of player $i$ for $a\in A(s)$ and $q(\cdot\mid s,a)\in\Delta(S)$ is a transition kernel. From an initial state $s_1$, at every stage $t\ge 1$ the players observe the history $h_t=(s_1,a_1,\dots,s_t)$, choose $a_t\in A(s_t)$ simultaneously (possibly at random), receive $r^i(s_t,a_t)$, and the next state $s_{t+1}$ is drawn from $q(\cdot\mid s_t,a_t)$. A behavior strategy profile $\sigma$ and $s_1$ induce a probability $\mathbb{P}_{s_1,\sigma}$ on plays. For a discount rate $\lambda\in(0,1]$ and a horizon $n\ge 1$ the payoffs are

$$
\gamma^i_\lambda(s_1,\sigma)=\mathbb{E}_{s_1,\sigma}\Big[\sum_{t=1}^{\infty}\lambda(1-\lambda)^{t-1}r^i(s_t,a_t)\Big],\qquad \gamma^i_n(s_1,\sigma)=\mathbb{E}_{s_1,\sigma}\Big[\frac{1}{n}\sum_{t=1}^{n}r^i(s_t,a_t)\Big].
$$

**Conventions.** The game is two-player zero-sum when $n=2$ and $r^1+r^2=0$. A strategy is stationary when its mixed action depends only on the current state. A state $s$ is absorbing when $q(s\mid s,a)=1$ for all $a\in A(s)$; an absorbing game has exactly one non-absorbing state, and a repeated game is the case $|S|=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shapley, L. S. (1953). Stochastic games. Proceedings of the National Academy of Sciences 39, 1095-1100. [doi:10.1073/pnas.39.10.1953](https://doi.org/10.1073/pnas.39.10.1953)
