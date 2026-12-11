# Second-order asymptotic expansion of localized kernel integrals on a submanifold

Integrating a radial ambient kernel of bandwidth $\varepsilon$ against a smooth function on an $m$-dimensional embedded compact Riemannian submanifold $M \subset \mathbb{R}^D$ yields a second-order expansion whose $\varepsilon^2$ coefficient is the Laplace–Beltrami operator plus an extrinsic curvature potential.

Let $M \subset \mathbb{R}^D$ be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary, let $\eta \colon [0, +\infty) \to [0, +\infty)$ be a radial kernel profile with exponential decay (such as $\eta(r) = \exp(-r^2/4)$) or compact support, and set $m_0 = \int_{\mathbb{R}^m} \eta(\|z\|_2)\,dz > 0$ and $m_2 = \int_{\mathbb{R}^m} z_1^2 \eta(\|z\|_2)\,dz > 0$. Define the continuum integral operator

$$(G_\varepsilon h)(x) = \frac{1}{\varepsilon^m} \int_M \eta\!\left(\frac{\|x - y\|_2}{\varepsilon}\right) h(y)\,d\mathrm{vol}_M(y).$$

Then for every $h \in C^3(M)$ and every $x \in M$, as $\varepsilon \downarrow 0$,

$$(G_\varepsilon h)(x) = m_0\, h(x) + \frac{m_2}{2}\, \varepsilon^2\bigl(\Delta_M h(x) + \omega(x)\, h(x)\bigr) + O(\varepsilon^3)$$

(and $O(\varepsilon^4)$ when $h \in C^4(M)$ by radial symmetry of odd moments), where $\Delta_M = \operatorname{div}_g \circ \operatorname{grad}_g$ is the [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md) (with the negative semidefinite sign convention $\Delta_M(\|x\|^2) = 2m$ in $\mathbb{R}^m$) and $\omega \in C^\infty(M)$ is a smooth function depending on the scalar curvature of $M$, the second fundamental form of the embedding $M \hookrightarrow \mathbb{R}^D$, and the radial moments of $\eta$, but independent of $h$.

## Depends on

- [Geometric epsilon-neighborhood and Gaussian kernel graphs on a submanifold](geometric-epsilon-and-gaussian-kernel-graphs.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, Lemma 8 (pp. 26–27).
- M. Hein, J.-Y. Audibert, and U. von Luxburg, [Graph Laplacians and their convergence on random neighborhood graphs](https://www.jmlr.org/papers/v8/hein07a.html), *Journal of Machine Learning Research* 8 (2007), 1325–1368, Proposition 22 and Theorem 25.
