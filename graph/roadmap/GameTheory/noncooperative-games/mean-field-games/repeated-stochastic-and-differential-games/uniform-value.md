# Uniform value

The uniform value of a long zero-sum dynamic game is a single number that each player can guarantee, up to any tolerance, with one strategy that works simultaneously in every sufficiently long finite game and every sufficiently patient discounted game.

**Setting.** A two-player zero-sum dynamic game with bounded stage payoffs and fixed initial data, such as a [stochastic game](stochastic-game.md) from a given initial state or a [repeated game with incomplete information](repeated-game-incomplete-information.md) with a given prior, with $n$-stage average payoffs $\gamma_n(\sigma,\tau)$ for $n\ge 1$ and discounted payoffs $\gamma_\lambda(\sigma,\tau)$ for $\lambda\in(0,1]$.

**Definition (Uniform value).** A real number $v$ is the uniform value if for every $\varepsilon>0$ there are strategies $\sigma_\varepsilon$ of player 1 and $\tau_\varepsilon$ of player 2, an integer $N_\varepsilon\ge 1$, and $\lambda_\varepsilon\in(0,1]$ such that for all strategies $\sigma,\tau$, all $n\ge N_\varepsilon$ and all $\lambda\in(0,\lambda_\varepsilon]$,

$$
\gamma_n(\sigma_\varepsilon,\tau)\ge v-\varepsilon,\quad \gamma_n(\sigma,\tau_\varepsilon)\le v+\varepsilon,\quad \gamma_\lambda(\sigma_\varepsilon,\tau)\ge v-\varepsilon,\quad \gamma_\lambda(\sigma,\tau_\varepsilon)\le v+\varepsilon.
$$

**Remarks.** The uniform value is unique when it exists, and then the $n$-stage values $v_n$ and discounted values $v_\lambda$ satisfy $\lim_{n\to\infty}v_n=\lim_{\lambda\to 0}v_\lambda=v$. When only the two inequalities for $\gamma_n$ are required one speaks of the uniform value for long finite games.

## Depends on

- [Stochastic game](stochastic-game.md)
- [Repeated game with incomplete information](repeated-game-incomplete-information.md)

## Proof depends on

None.

## Sources

- Mertens, J.-F., and Neyman, A. (1981). Stochastic games. International Journal of Game Theory 10, 53-66. [doi:10.1007/bf01769259](https://doi.org/10.1007/bf01769259)
