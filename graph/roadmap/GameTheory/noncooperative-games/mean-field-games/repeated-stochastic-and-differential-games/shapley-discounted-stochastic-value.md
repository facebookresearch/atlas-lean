# Shapley's value of discounted stochastic games

Every finite two-player zero-sum discounted stochastic game has a value, characterized as the unique fixed point of a contraction built from one-shot matrix games, and both players have stationary optimal strategies.

**Setting.** A two-player zero-sum [stochastic game](stochastic-game.md) with finite $S$ and finite $A^1(s)$, $A^2(s)$, payoff $r=r^1$ and discount rate $\lambda\in(0,1]$. For $f\in\mathbb{R}^S$ define the Shapley operator

$$
\Phi_\lambda(f)(s)=\operatorname{val}\Big[\lambda r(s,\cdot)+(1-\lambda)\sum_{s'\in S}q(s'\mid s,\cdot)f(s')\Big],
$$

where $\operatorname{val}$ is the value of the matrix game on $A^1(s)\times A^2(s)$ extended multilinearly to mixed actions.

**Theorem (Shapley 1953).** $\Phi_\lambda$ is a contraction of modulus $1-\lambda$ in the sup norm on $\mathbb{R}^S$. Its unique fixed point $v_\lambda$ is the value of the $\lambda$-discounted game from every initial state, and stationary strategies prescribing at each $s$ optimal mixed actions of the matrix game defining $\Phi_\lambda(v_\lambda)(s)$ are optimal for the respective players.

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

None.

## Sources

- Shapley, L. S. (1953). Stochastic games. Proceedings of the National Academy of Sciences 39, 1095-1100. [doi:10.1073/pnas.39.10.1953](https://doi.org/10.1073/pnas.39.10.1953)
