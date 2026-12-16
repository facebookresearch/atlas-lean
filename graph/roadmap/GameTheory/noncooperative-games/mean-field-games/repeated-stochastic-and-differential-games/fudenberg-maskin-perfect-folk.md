# Fudenberg-Maskin perfect folk theorem

In discounted repeated games with perfect monitoring, every feasible payoff vector giving each player strictly more than the minmax level is a subgame perfect equilibrium payoff once players are patient enough, provided the payoff set is full-dimensional.

**Setting.** A finite stage game with players $N=\{1,\dots,n\}$, $n\ge 2$, action sets $A_i$ and payoffs $g_i$; feasible set $V=\operatorname{co}\,g(A)$; mixed minmax payoffs

$$
\underline{v}_i=\min_{\alpha_{-i}\in\prod_{j\ne i}\Delta(A_j)}\ \max_{a_i\in A_i}g_i(a_i,\alpha_{-i});
$$

and $V^*=\{v\in V:v_i>\underline{v}_i\ \text{for all}\ i\}$. The supergame has discount factor $\delta\in(0,1)$, payoffs $(1-\delta)\sum_{t\ge 1}\delta^{t-1}g_i(a_t)$, perfect monitoring of realized actions and a public randomization device each period; $E(\delta)$ is its set of subgame perfect equilibrium payoffs.

**Theorem (Fudenberg-Maskin 1986).** Suppose $\dim V=n$, or $n=2$. Then for every $v\in V^*$ there is $\underline{\delta}\in(0,1)$ such that $v\in E(\delta)$ for all $\delta\in(\underline{\delta},1)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Full dimension yields player-specific punishments: points $v^i\in V^*$ with $v^i_i<v_i$ and $v^i_i<v^j_i$ for $j\ne i$.
- Strategy: play toward $v$; after a deviation by $i$, minmax $i$ for a fixed number of periods, then move to $v^i$.
- For $\delta$ near 1 the minmax phase deters deviations, and the reward phase compensates punishers so that punishing is optimal; unobserved mixing in the minmax phase is handled by making continuation payoffs depend on realized actions.
- For $n=2$ mutual minmaxing replaces player-specific punishments.

## Sources

- Fudenberg, D., and Maskin, E. (1986). The folk theorem in repeated games with discounting or with incomplete information. Econometrica 54, 533-554. [doi:10.2307/1911307](https://doi.org/10.2307/1911307)
