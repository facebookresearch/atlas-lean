# Harsanyi's disturbed game

Let $G$ be a finite game in strategic form with finite player set $N$, nonempty finite pure strategy sets $S_i$, $S=\prod_i S_i$, and payoffs $G_i\colon S\to\mathbb{R}$. Let $\theta_1,\dots,\theta_n$ be independent random vectors, $\theta_i=(\theta_i(s))_{s\in S}$, such that every $\theta_i$ takes values in $[-1,1]^S$ and has an absolutely continuous distribution whose density is continuously differentiable on the range of $\theta_i$.

For $\varepsilon\gt 0$, the disturbed game $G^{\varepsilon}$ is the Bayesian game with player set $N$, a single state of nature, type sets $T_i=[-1,1]^S$, the common prior equal to the joint distribution of $(\theta_1,\dots,\theta_n)$, action sets $S_i$, and payoffs

$$
u_i(s,\theta)=G_i(s)+\varepsilon\theta_i(s),\qquad s\in S,\quad\theta=(\theta_1,\dots,\theta_n).
$$

Each player $i$ privately observes $\theta_i$. A pure strategy of player $i$ in $G^{\varepsilon}$ is a Borel measurable map $b_i\colon[-1,1]^S\to S_i$. A Bayesian equilibrium of $G^{\varepsilon}$ is an equilibrium in distributional strategies of this Bayesian game.

## Depends on

- [Bayesian game with a common prior](../bayesian-type-spaces-and-global-games/bayesian-game.md)
- [Equilibrium in distributional strategies](../bayesian-type-spaces-and-global-games/equilibrium-in-distributional-strategies.md)

## Sources

- John C. Harsanyi, "Games with randomly disturbed payoffs: A new rationale for mixed-strategy equilibrium points", *International Journal of Game Theory* 2(1):1–23, 1973, [doi:10.1007/bf01737554](https://doi.org/10.1007/bf01737554), Section 3, pp. 4–5, equation (12) and conditions (15)–(17).
