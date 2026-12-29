# Norm and Dirichlet energy of the kernel interpolant

For the unnormalized forms and the transport cells, take an admissible bandwidth $h$. Every real function $u$ on the sample satisfies

$$
\left|\|Iu\|^2-\|u\|_n^2\right|\le C_0h\|u\|_n\sqrt{b_h(u)},\qquad
D(Iu)\le(1+C_1h+C_2\delta/h+C_3h^2)b_h(u).
$$

The constants depend only on $m,a,L_p,\eta$ and, for $C_3$, the curvature bound $K$.

## Depends on

- [Dirichlet forms for the unnormalized graph on a sampled manifold](dirichlet-forms-for-sampled-manifolds.md)
- [Transport cells, discretization and kernel interpolation](transport-cells-and-kernel-interpolation.md)

## Proof depends on

None.

## Expansion

Separate the smoothing estimates in Lemmas 8–9 from the comparison of the nonlocal energy at radius $h-2\delta$ with graph energy in (4.6) and the extension error in (4.7).

## Sources

- N. García Trillos, M. Gerlach, M. Hein and D. Slepčev, [*Error estimates for spectral convergence of the graph Laplacian on random geometric graphs toward the Laplace–Beltrami operator*](https://doi.org/10.1007/s10208-019-09436-w), Found. Comput. Math. 20 (2020), 827–887, [arXiv:1801.10108v1](https://arxiv.org/pdf/1801.10108v1#page=45), Lemma 14(i)–(ii), pp. 45–48, both weights identically one.
