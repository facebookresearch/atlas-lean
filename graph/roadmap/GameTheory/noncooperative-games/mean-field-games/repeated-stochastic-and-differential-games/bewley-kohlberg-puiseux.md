# Bewley-Kohlberg asymptotic value of stochastic games

The discounted value of a finite zero-sum stochastic game is a Puiseux series in the discount rate near zero, so the discounted and finite-horizon values converge to the same limit as players become patient.

**Setting.** A two-player zero-sum [stochastic game](stochastic-game.md) with finite states and actions, discounted values $v_\lambda(s)$ for $\lambda\in(0,1]$ and $n$-stage values $v_n(s)$ for $n\ge 1$.

**Theorem (Bewley-Kohlberg 1976).** There are $\lambda_0\in(0,1]$, an integer $M\ge 1$ and real coefficients $c_k(s)$ such that for every state $s$ and every $\lambda\in(0,\lambda_0)$ the series below converges absolutely and

$$
v_\lambda(s)=\sum_{k=0}^{\infty}c_k(s)\,\lambda^{k/M}.
$$

Consequently $\lim_{\lambda\to 0}v_\lambda(s)$ and $\lim_{n\to\infty}v_n(s)$ exist and both equal $c_0(s)$.

## Depends on

- [Stochastic game](stochastic-game.md)

## Proof depends on

- [Shapley's value of discounted stochastic games](shapley-discounted-stochastic-value.md)

## Expansion

- The fixed-point equation $v=\Phi_\lambda(v)$ is a first-order statement over the reals, so the graph of $\lambda\mapsto v_\lambda$ is semialgebraic by Tarski-Seidenberg.
- A semialgebraic function of one variable admits a Puiseux expansion near $0$, giving the series and the limit $c_0$.
- An operator approach compares $v_n$ with $v_{1/n}$ using the bounded variation of $\lambda\mapsto v_\lambda$ implied by the expansion.

## Sources

- Bewley, T., and Kohlberg, E. (1976). The asymptotic theory of stochastic games. Mathematics of Operations Research 1, 197-208. [doi:10.1287/moor.1.3.197](https://doi.org/10.1287/moor.1.3.197)
