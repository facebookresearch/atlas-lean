# Stationary saddle for total expected reward

In a finite two-player zero-sum game,
assume each state gives both players nonempty finite move sets and the probability of stopping
after any move pair is at least $1-q>0$. The transition masses are nonnegative and the real
reward is paid to the row player. There is a fixed continuation value $v$ and one stationary
lottery (depending only on the current state) for each player. Against any history-dependent
opponent, from every history ending at $s$, expected rewards truncated after $k$ stages
converge as $k$ grows. The row lottery guarantees a limit at least $v(s)$ and the column
lottery a limit at most $v(s)$; playing both therefore gives exactly $v(s)$.

## Sources

- L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), Theorems 1–2, pp. 1096–1097.
