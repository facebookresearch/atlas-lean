# Truncated expected reward under behavioral play

Two players observe the current state
and past states and moves; independently they sample from their respective action lotteries
$X,Y$. A move pair $(i,j)$ at $s$ pays the row player $g(s,i,j)$ and continues to $t$ with
probability $P(s,i,j,t)$. Missing mass stops play. Starting at a given history and state, this
recursion sums expected rewards for at most $k$ more stages with zero terminal payment.

## Sources

- L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), pp. 1095–1097, finite truncations in the proof of Theorems 1–2; the public history recursion is defined here.
