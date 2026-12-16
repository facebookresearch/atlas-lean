# Mertens-Neyman existence of the uniform value

Every finite two-player zero-sum stochastic game has a uniform value: each player has strategies that are nearly optimal simultaneously in all long finite games and all sufficiently patient discounted games.

**Setting.** A two-player zero-sum [stochastic game](stochastic-game.md) with finitely many states and actions, with discounted values $v_\lambda$.

**Theorem (Mertens-Neyman 1981).** From every initial state $s$ the game has a [uniform value](uniform-value.md) $v_\infty(s)$, and

$$
v_\infty(s)=\lim_{\lambda\to 0}v_\lambda(s)=\lim_{n\to\infty}v_n(s).
$$

## Depends on

- [Stochastic game](stochastic-game.md)
- [Uniform value](uniform-value.md)

## Proof depends on

- [Shapley's value of discounted stochastic games](shapley-discounted-stochastic-value.md)
- [Bewley-Kohlberg asymptotic value of stochastic games](bewley-kohlberg-puiseux.md)

## Expansion

- From the Puiseux expansion, $\lambda\mapsto v_\lambda$ has bounded variation near $0$, which is the key analytic input.
- Player 1 plays at each stage an optimal stationary action of the $\lambda_t$-discounted game, where $\lambda_t$ is updated from a statistic of realized payoffs relative to the current value estimate.
- A supermartingale argument shows the payoff statistic stays controlled, giving guarantees $v_\infty-\varepsilon$ uniformly in long horizons and small discount rates; player 2 is symmetric.

## Sources

- Mertens, J.-F., and Neyman, A. (1981). Stochastic games. International Journal of Game Theory 10, 53-66. [doi:10.1007/bf01769259](https://doi.org/10.1007/bf01769259)
