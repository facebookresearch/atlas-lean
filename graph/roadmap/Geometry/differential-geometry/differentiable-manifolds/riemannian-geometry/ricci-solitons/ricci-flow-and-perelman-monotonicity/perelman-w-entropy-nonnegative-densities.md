# Perelman's W-entropy in nonnegative density variables

Let $M$ be a nonempty closed $n$-dimensional manifold, $n\ge 2$, with Riemannian metric $g$, and let $\tau>0$. Write $R_g$ for [scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md) and $dV_g$ for Riemannian volume. For a nonnegative Lipschitz function $\Phi:M\to[0,\infty)$, write $\nabla_g\Phi$ for its gradient, defined almost everywhere. The nonnegative-density expression for Perelman's W-entropy is

$$
\mathcal W_\Phi(g,\Phi,\tau)
=
(4\pi\tau)^{-n/2}
\int_M
\left[4\tau|\nabla_g\Phi|_g^2
+(\tau R_g-n)\Phi^2-2\Phi^2\log\Phi\right]dV_g.
$$

At points where $\Phi=0$, the term $\Phi^2\log\Phi$ is defined to be $0$, so the integrand there is $4\tau|\nabla_g\Phi|_g^2$.

## Depends on

- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

None.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, proof of Theorem 13.3.
