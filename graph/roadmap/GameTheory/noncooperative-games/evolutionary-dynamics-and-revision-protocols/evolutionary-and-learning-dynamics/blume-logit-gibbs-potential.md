# Blume's logit dynamics and Gibbs measures in potential games

Blume's log-linear revision process, in which one randomly chosen player at a time picks a strategy with probability proportional to the exponential of its payoff, is reversible, and in potential games its stationary law is the Gibbs measure of the potential.

**Setting.** Consider a finite $n$-player game with finite action sets $X_i$, $X=\prod_i X_i$ and payoffs $u_i$, having an exact potential $\Phi:X\to\mathbb{R}$: $u_i(y_i,x_{-i})-u_i(x)=\Phi(y_i,x_{-i})-\Phi(x)$ for all $i$, $x$ and $y_i$. Log-linear revision with parameter $\beta\ge 0$: each step one player $i$ is chosen with probability $1/n$ and switches to $y_i\in X_i$ with probability

$$
p^\beta_i(y_i\mid x_{-i})=\frac{\exp(\beta\,u_i(y_i,x_{-i}))}{\sum_{w_i\in X_i}\exp(\beta\,u_i(w_i,x_{-i}))}.
$$

**Theorem (Blume 1993).** For every $\beta\ge 0$ the chain is irreducible, aperiodic and reversible, with unique stationary distribution

$$
\pi^\beta(x)=\frac{\exp(\beta\,\Phi(x))}{\sum_{y\in X}\exp(\beta\,\Phi(y))},\qquad x\in X.
$$

As $\beta\to\infty$, $\pi^\beta$ converges to the uniform distribution on $\arg\max_X\Phi$; with noise $\varepsilon=e^{-\beta}$, the stochastically stable profiles are exactly the potential maximizers.

**Conventions.** Blume derived this for games of pairwise interaction on a graph, which are potential games; the detailed-balance computation is identical for every finite exact potential game. A continuous-time version with independent Poisson revision clocks has the same stationary law.

## Depends on

- [Stochastically stable state](stochastically-stable-state.md)

## Proof depends on

None.

## Sources

- Blume, L. E. (1993). The statistical mechanics of strategic interaction. Games and Economic Behavior 5, 387-424. [doi:10.1006/game.1993.1023](https://doi.org/10.1006/game.1993.1023)
