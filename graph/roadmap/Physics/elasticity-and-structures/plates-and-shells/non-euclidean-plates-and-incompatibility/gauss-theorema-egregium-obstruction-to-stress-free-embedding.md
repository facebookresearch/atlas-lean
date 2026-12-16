# Gauss Theorema Egregium obstruction to flat stress-free embeddings

By Gauss's Theorema Egregium, any $C^3$ isometric immersion of a two-dimensional target metric into $\mathbb{R}^3$ has extrinsic Gaussian curvature equal to the intrinsic Gaussian curvature of the target metric, obstructing flat stress-free embeddings whenever $K_{\bar a} \neq 0$.

**Theorem.** Let $\omega \subset \mathbb{R}^2$ be a connected open domain equipped with a $C^2$ Riemannian target metric $\bar a = (\bar a_{\alpha\beta})$ ($\alpha, \beta \in \{1, 2\}$) with intrinsic Gaussian curvature $K_{\bar a} \colon \omega \to \mathbb{R}$. Let $y \in C^3(\omega; \mathbb{R}^3)$ be an immersion with induced first fundamental form $a_{\alpha\beta} = \partial_\alpha y \cdot \partial_\beta y$ and second fundamental form $b_{\alpha\beta} = \partial_\alpha \partial_\beta y \cdot \mathbf{N}$, where

$$
\mathbf{N} = \frac{\partial_1 y \times \partial_2 y}{|\partial_1 y \times \partial_2 y|}
$$

is the unit normal field.

**1. (Gauss equation for isometric immersions.)** If $y$ is an isometric immersion ($a = \bar a$ on $\omega$), then everywhere on $\omega$,

$$
\frac{\det b}{\det \bar a} = K_{\bar a}.
$$

**2. (Obstruction to planar stress-free states.)** If $K_{\bar a}(x_0) \neq 0$ at some $x_0 \in \omega$, then no $C^3$ planar immersion $y(\omega) \subset \mathbb{R}^2 \times \{0\}$ can satisfy $a = \bar a$ in any neighborhood of $x_0$; every stress-free realization of $\bar a$ must curve out of the plane with nonzero second fundamental form, and any planar configuration must sustain nonzero in-plane stretching strain $a - \bar a \neq 0$.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Second fundamental form of a level set](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Proof depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Second fundamental form of a level set](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- M. P. do Carmo, *Differential Geometry of Curves and Surfaces* (Prentice-Hall, 1976; 2nd ed. Dover, 2016), Chapter 4, Section 4-3 (The Gauss Equations and Theorema Egregium), [ISBN 978-0-486-80699-0](https://store.doverpublications.com/products/9780486806990).
- E. Efrati, E. Sharon, and R. Kupferman, "Elastic theory of unconstrained non-Euclidean plates", *Journal of the Mechanics and Physics of Solids* 57 (2009), 762–775, Section 3, [doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004).
