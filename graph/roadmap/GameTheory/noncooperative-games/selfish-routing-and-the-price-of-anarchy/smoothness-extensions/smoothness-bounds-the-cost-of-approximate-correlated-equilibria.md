# Smoothness bounds the cost of approximate correlated equilibria

Let $G$ be a cost-minimisation game with finitely many players and finitely many pure strategies for each player. Assume $G$ is $(\lambda,\mu)$-smooth with $\mu<1$ (Roughgarden assumes nonnegative social cost; the statement without nonnegativity is derived here). If $\sigma$ is an approximate correlated equilibrium in which player $i$ gains at most $\varepsilon_i$ from any switching function, then for every profile $s^*$,

$$
\mathbb{E}_{s \sim \sigma}[C(s)] \le \frac{\lambda\, C(s^*) + \sum_i \varepsilon_i}{1 - \mu}.
$$

In particular mixed Nash equilibria and exact correlated equilibria cost at most $\frac{\lambda}{1-\mu} C(s^*)$.

## Sources

- Tim Roughgarden, "Intrinsic Robustness of the Price of Anarchy", Journal of the ACM, 2015.
