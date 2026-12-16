# Benoit-Krishna finitely repeated folk theorem

If every player has two stage-game Nash equilibria that give that player different payoffs, then long finitely repeated games can sustain approximately any feasible strictly individually rational payoff in subgame perfect equilibrium.

**Setting.** A finite stage game with players $N=\{1,\dots,n\}$, $n\ge 2$, action sets $A_i$ and payoffs $g_i$; $V=\operatorname{co}\,g(A)$; pure minmax payoffs $\underline{w}_i=\min_{a_{-i}}\max_{a_i}g_i(a_i,a_{-i})$; $V^*=\{v\in V:v_i>\underline{w}_i\ \text{for all}\ i\}$. The $T$-fold repetition $G^T$, $T\ge 1$, has perfect monitoring and average payoffs $\frac1T\sum_{t=1}^Tg(a_t)$.

**Theorem (Benoit-Krishna 1985).** Assume $\dim V=n$ and that for each player $i$ there are Nash equilibria $e(i)$ and $e'(i)$ of the stage game with $g_i(e(i))>g_i(e'(i))$. Then for every $v\in V^*$ and $\varepsilon>0$ there is $T_0$ such that for every $T\ge T_0$ the game $G^T$ has a subgame perfect equilibrium $\sigma$ with

$$
\Big\|\frac{1}{T}\sum_{t=1}^{T}\mathbb{E}_\sigma\,g(a_t)-v\Big\|_\infty<\varepsilon.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Endgame: a final block of stage Nash equilibria arranged so that each player's last-block payoff can be lowered by switching $e(i)$ to $e'(i)$, creating a credible reward differential.
- Main phase: a cycle of pure profiles averaging close to $v$; a deviation triggers minmaxing of the deviator, then player-specific continuation using full dimensionality.
- The finite endgame length is independent of $T$, so its weight in the average vanishes as $T$ grows.

## Sources

- Benoit, J.-P., and Krishna, V. (1985). Finitely repeated games. Econometrica 53, 905-922. [doi:10.2307/1912660](https://doi.org/10.2307/1912660)
