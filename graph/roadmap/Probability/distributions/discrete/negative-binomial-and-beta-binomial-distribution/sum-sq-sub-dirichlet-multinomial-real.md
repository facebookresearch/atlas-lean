# Variance of the Dirichlet–multinomial law

For parameters $a = (a_0, \dots, a_m)$ with
positive entries, a natural number `N` and an index `i`, write $A = \sum_j a_j$ and
$p_i = a_i / A$. Under `dirichletMultinomialReal N a`, the count $x_i$ has variance
$N p_i (1 - p_i) (N + A) / (1 + A)$:
$\sum_x (x_i - N p_i)^2$ `dirichletMultinomialReal N a x` $= N p_i (1 - p_i) (N + A) / (1 + A)$.

## Sources

- derived here, from `sum_dirichletMultinomialReal`, `sum_mul_dirichletMultinomialReal` and `sum_mul_sub_one_dirichletMultinomialReal`.
