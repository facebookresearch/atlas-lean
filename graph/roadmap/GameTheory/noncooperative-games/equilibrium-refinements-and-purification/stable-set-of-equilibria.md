# Stable set of equilibria

Fix a finite player set $N$ and nonempty finite pure strategy sets $S_i$, let $S=\prod_i S_i$, and let $\Sigma=\prod_i\Delta(S_i)$ be the set of mixed strategy profiles, with the Euclidean distance. A game is a payoff vector $G=(G_i(s))_{i\in N,s\in S}\in\mathbb{R}^{N\times S}$, extended multilinearly to $G_i(\sigma)$ for $\sigma\in\Sigma$. A mixed strategy $\tau_i$ is completely mixed if $\tau_i(s_i)\gt 0$ for every $s_i\in S_i$.

For a completely mixed profile $\tau\in\Sigma$ and numbers $\delta=(\delta_i)_{i\in N}$ with $0\lt\delta_i\lt 1$, the perturbed game $G(\delta,\tau)$ has the same strategy sets and the payoffs $\sigma\mapsto G_i(\rho(\sigma))$, where $\rho_j(\sigma)=(1-\delta_j)\sigma_j+\delta_j\tau_j$ for every $j$: every strategy chosen by player $j$ is replaced by $(1-\delta_j)\sigma_j+\delta_j\tau_j$ before payoffs are computed. A profile $\sigma$ is a Nash equilibrium of $G(\delta,\tau)$ if it is a mixed Nash equilibrium of the finite game with these payoffs.

A closed set $T\subseteq\Sigma$ of mixed Nash equilibria of $G$ has property (S) if for every $\varepsilon\gt 0$ there is $\delta_0\gt 0$ such that, for every completely mixed $\tau\in\Sigma$ and every $\delta$ with $0\lt\delta_i\lt\delta_0$ for all $i$, the perturbed game $G(\delta,\tau)$ has a Nash equilibrium within distance $\varepsilon$ of $T$. A set of equilibria of $G$ is stable if it has property (S) and no proper closed subset of it has property (S).

## Depends on

- [Mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md)

## Sources

- Elon Kohlberg and Jean-François Mertens, "On the Strategic Stability of Equilibria", *Econometrica* 54(5):1003–1037, 1986, [doi:10.2307/1912320](https://doi.org/10.2307/1912320), Section 3.5, p. 1027.
