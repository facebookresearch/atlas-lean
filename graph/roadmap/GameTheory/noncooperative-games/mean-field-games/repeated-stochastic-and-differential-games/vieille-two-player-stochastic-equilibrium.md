# Vieille's equilibrium payoffs in two-player stochastic games

Every finite two-player nonzero-sum stochastic game has, for every tolerance, a uniform epsilon-equilibrium: a profile from which no player gains more than epsilon in any sufficiently long finite game.

**Setting.** A two-player [stochastic game](stochastic-game.md) with finite $S$, finite action sets, arbitrary payoffs $r^1,r^2$ and $n$-stage payoffs $\gamma^i_n$. A profile $\sigma$ is a uniform $\varepsilon$-equilibrium from $s_1$ if there is $N\ge 1$ such that for all $n\ge N$, each $i\in\{1,2\}$ and every strategy $\tau^i$,

$$
\gamma^i_n(s_1,\tau^i,\sigma^{-i})\le\gamma^i_n(s_1,\sigma)+\varepsilon.
$$

**Theorem (Vieille 2000).** For every initial state $s_1$ and every $\varepsilon>0$ the game has a uniform $\varepsilon$-equilibrium from $s_1$.

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

None.

## Expansion

- Part I reduces the problem to positive absorbing recursive games, using the uniform value of zero-sum games and threats at the min-max levels.
- Part II proves existence in recursive games with positive absorbing payoffs via perturbed discounted stationary equilibria and an analysis of their limits as solvable sets.
- Strategies combine a stationary main path with statistical tests of the opponent's play, punishing detected deviations at min-max levels.

## Sources

- Vieille, N. (2000). Two-player stochastic games I: a reduction; II: the case of recursive games. Israel Journal of Mathematics 119. Part II: [Two-player stochastic games II: The case of recursive games](https://doi.org/10.1007/bf02810664)
