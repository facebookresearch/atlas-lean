# One-stage update in a stochastic game

In a finite-state zero-sum game with $m_s$ row moves
and $n_s$ column moves at state $s$, let $g(s,i,j)$ be the immediate reward to the row player. Let
$P(s,i,j,t)$ be the probability of moving to state $t$; any missing mass means stopping.
Given terminal values $v$, the update at $s$ is the mixed matrix-game value with entries
$g(s,i,j)+\sum_t P(s,i,j,t)v(t)$.

## Sources

- L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), “Existence of a Solution,” definition of $T$ before Theorem 1, pp. 1096–1097.
