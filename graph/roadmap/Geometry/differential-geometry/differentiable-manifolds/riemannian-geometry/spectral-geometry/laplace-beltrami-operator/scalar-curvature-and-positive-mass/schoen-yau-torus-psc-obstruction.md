# Schoen–Yau minimal hypersurface descent and positive scalar curvature obstruction on tori

In dimensions $3 \le n \le 7$, every closed two-sided stable minimal hypersurface inside a Riemannian manifold of positive scalar curvature itself admits a metric of positive scalar curvature; inductive descent across homology classes proves that no torus $T^n$ ($3 \le n \le 7$) admits a metric of positive scalar curvature and that every metric on $T^n$ with $R_g \ge 0$ is flat.

Let $(M^n, g)$ be a closed, oriented smooth Riemannian manifold without boundary of dimension $3 \le n \le 7$.

1. (**Minimal hypersurface descent.**) Suppose $R_g > 0$ everywhere on $M^n$, and let $\Sigma^{n-1} \subset (M^n, g)$ be a closed, connected, two-sided, stable smooth minimal hypersurface ($H_\Sigma = 0$). Combining the second variation stability inequality with the Gauss equation $R_g = R_\Sigma + 2\operatorname{Ric}_g(\nu, \nu) + |A|^2$ yields

$$\int_\Sigma \left(|\nabla_\Sigma \phi|^2 + \frac{1}{2} R_\Sigma \phi^2\right) d\mu \ge \frac{1}{2} \int_\Sigma \bigl(R_g + |A|^2\bigr)\phi^2\,d\mu > 0 \qquad \text{for all } \phi \in C^\infty(\Sigma) \setminus \{0\}.$$

For $n = 3$, testing with $\phi \equiv 1$ and applying Gauss–Bonnet gives $2\pi\chi(\Sigma) = \frac{1}{2}\int_\Sigma R_\Sigma\,d\mu > 0$, so $\Sigma \cong S^2$. For $4 \le n \le 7$, since $\frac{n-3}{4(n-2)} < \frac{1}{2}$, the first eigenfunction $u > 0$ of the conformal Laplacian $-\Delta_\Sigma + \frac{n-3}{4(n-2)} R_\Sigma$ has strictly positive eigenvalue $\lambda_1 > 0$, and the conformal metric $\tilde g = u^{4/(n-3)} g_\Sigma$ on $\Sigma^{n-1}$ has strictly positive scalar curvature.

2. (**Obstruction on tori and flatness rigidity.**) For every $3 \le n \le 7$, the $n$-torus $T^n$ (and more generally any closed oriented $n$-manifold admitting a map of nonzero degree to $T^n$, such as $T^n \# X$) admits no smooth Riemannian metric of strictly positive scalar curvature, with no spin assumption required. Moreover, every smooth Riemannian metric $g$ on $T^n$ ($3 \le n \le 7$) with $R_g \ge 0$ everywhere is flat ($\operatorname{Rm}_g \equiv 0$).

## Depends on

- [Manifolds admitting a metric of positive scalar curvature](../../../curvature-of-riemannian-manifolds/admits-positive-scalar-curvature-metric.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Conformal rescaling of a Riemannian metric](../../../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [First and second variation of hypersurface area and the Jacobi operator](../../../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/geometric-flows-and-variational-hypersurfaces/mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)

## Proof depends on

- [First and second variation of hypersurface area and the Jacobi operator](../../../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/geometric-flows-and-variational-hypersurfaces/mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Conformal rescaling of a Riemannian metric](../../../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [Gauss–Bonnet–Chern theorem](../../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Sources

- R. Schoen and S.-T. Yau, [*Existence of incompressible minimal surfaces and the topology of three dimensional manifolds with non-negative scalar curvature*](https://doi.org/10.2307/1971247), Ann. of Math. (2) 110 (1979), 127–142, Theorem 1.
- R. Schoen and S.-T. Yau, [*On the structure of manifolds with positive scalar curvature*](https://doi.org/10.1007/BF01647970), Manuscripta Math. 28 (1979), 159–183, Theorems 1 and 2 and Corollary 2.
