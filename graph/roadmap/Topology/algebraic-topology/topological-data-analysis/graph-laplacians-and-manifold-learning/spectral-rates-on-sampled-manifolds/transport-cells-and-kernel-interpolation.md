# Transport cells, discretization and kernel interpolation

Use the sampled manifold and kernel of the unnormalized Dirichlet forms. For transport maps from $\mu$ to $\mu_n$, put

$$
\delta=\min_{T_\#\mu=\mu_n}\operatorname*{ess\,sup}_{x\sim\mu} d(x,T(x)),\qquad U_i=T^{-1}(\{X_i\})
$$

with $T$ a minimizing map for the cells. The cell average and the cellwise extension are

$$
(Pf)(X_i)=n\int_{U_i}f\,d\mu,\qquad P^*u=u\circ T.
$$

Call the bandwidth admissible for these cells if

$$
(m+5)\delta<h<\min\{1,i_0/10,1/\sqrt{mK},R/\sqrt{27m}\}.
$$

For such $h$, set $r=h-2\delta$, $\psi(t)=\sigma^{-1}\int_t^\infty s\eta(s)\,ds$ for $t\ge0$ and $K_r(x,y)=r^{-m}\psi(d(x,y)/r)$. The interpolant of a graph function is

$$
(Iu)(x)=\frac{\int_M K_r(x,y)(P^*u)(y)\,dV(y)}{\int_M K_r(x,y)\,dV(y)}.
$$

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Monge's optimal transport problem and Kantorovich relaxation](../../../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)

## Proof depends on

None.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=10), (1.13), p. 10, Assumption 3, p. 11, (1.21)–(1.24), p. 14, and §3, pp. 35–36, through (3.5).
