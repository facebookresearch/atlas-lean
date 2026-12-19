# Prior and sampling Fisher information jointly bound Bayes squared error

Consider a real parameter on $[a,b]$, $a\lt b$, with prior density $h^2$ of integral one,
and a finite observation alphabet with conditional probabilities $g_y^2$ summing to one.
The real amplitudes $h,g_y$ are differentiable with continuous derivatives, and $h$ vanishes
at both endpoints. For every estimator $T_y$ the prior-averaged mean squared error times
$4\int_a^b(h'^2+h^2\sum_y(g'_y)^2)$ is at least one. The two terms are the prior and
prior-averaged sampling Fisher information in square-root-density coordinates.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §29.2, Theorem 29.2, (29.8)–(29.10), pp. 578–579, specialized to finite observations and continuously differentiable density amplitudes. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
