# Norm and Dirichlet energy of cell averages

For the unnormalized forms and the transport cells, take an admissible bandwidth $h$. For every $f\in H^1(M)$ the discretization satisfies

$$
\left|\|Pf\|_n^2-\|f\|^2\right|\le C_0\delta\|f\|\sqrt{D(f)},\qquad
b_h(Pf)\le (1+C_1h+C_2\delta/h+C_3h^2)D(f).
$$

The constants are independent of $n,h,f$ and the sample. They depend only on $m,a,L_p,\eta$ and, for $C_3$, the curvature bound $K$ and reach $R$.

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Transport cells, discretization and kernel interpolation](transport-cells-and-kernel-interpolation.md)

## Proof depends on

None.

## Expansion

Expand the cellwise mean-square error in Lemma 12 and the nonlocal energy bound in Lemma 5, including the conversion from ambient to intrinsic radii in Proposition 2.

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=42), Lemma 13(i)–(ii), pp. 42–44, both weights identically one.
