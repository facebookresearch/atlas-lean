# Geometric convergence of stochastic game value iteration

Suppose every state in a
finite two-player zero-sum game has nonempty finite action sets, real stage rewards and
nonnegative transition probabilities. Suppose every state and action pair has total
continuation probability at most $q$, with $0\le q<1$. There is exactly one vector $v$ equal
to its Shapley update (the value of playing one stage and then receiving the continuation
value). Starting from any terminal vector $w$, the iterates converge to $v$ in the maximum
norm. Their error after $k$ updates is bounded by $q^k\|w-v\|_\infty$.

## Sources

- L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), “Existence of a Solution,” (2)–(3) and Theorem 1, pp. 1096–1097, for the value recursion and its unique limit; the explicit iterate estimate is proved here.
