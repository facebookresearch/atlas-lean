# Stationary security under a positive stopping chance

Consider a finite zero-sum game
with real stage rewards $g$, at least one move per player and state, and nonnegative transition
masses whose sum for each state and move pair is at most $q<1$. There are state-dependent
lotteries for both players and a fixed value vector $v$ for the Shapley update. For every past
history and state $s$, against any opponent who can condition on all previous states and moves,
the row lottery guarantees at least $v(s)-q^k\|v\|_\infty$ in expected reward over $k$ more
stages. The column lottery guarantees at most $v(s)+q^k\|v\|_\infty$ on the same horizon.
Thus either guarantee can be made arbitrarily close to the value without changing strategy.

## Sources

- L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), Theorem 2 and its finite-horizon argument, p. 1097; the uniform bounds with terminal error $q^k\|v\|_\infty$ are proved here.
