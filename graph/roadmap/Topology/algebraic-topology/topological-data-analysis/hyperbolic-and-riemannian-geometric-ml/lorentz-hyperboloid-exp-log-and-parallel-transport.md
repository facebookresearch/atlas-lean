# Lorentz hyperboloid tangent projection, exponential/logarithmic maps, and parallel transport

On the Lorentz hyperboloid model $\mathbb{H}^n \subset \mathbb{R}^{1, n}$, orthogonal tangent projection, the Riemannian exponential and logarithmic maps, and parallel transport along geodesics have elementary closed-form formulas free of boundary singularities.

Let $\mathbb{R}^{1, n} = \mathbb{R} \times \mathbb{R}^n$ be [Lorentzian space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/minkowski-space-and-causal-cones/minkowski.md) with Lorentz bilinear form $\langle x, y\rangle_{\mathcal{L}} = -x_0 y_0 + \sum_{i=1}^n x_i y_i$, and let $\mathbb{H}^n = \{x \in \mathbb{R}^{1, n} : \langle x, x\rangle_{\mathcal{L}} = -1,\; x_0 > 0\}$ be the [hyperboloid model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/hyperboloid-model/hyperboloid.md) (isometric to the [Poincaré ball](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)) with distance $d_{\mathbb{H}^n}(x, y) = \operatorname{arcosh}(-\langle x, y\rangle_{\mathcal{L}})$.

1. *Tangent space and orthogonal projection:* At $x \in \mathbb{H}^n$, $T_x \mathbb{H}^n = \{v \in \mathbb{R}^{1, n} : \langle x, v\rangle_{\mathcal{L}} = 0\}$ carries the positive-definite inner product $\langle u, v\rangle_x = \langle u, v\rangle_{\mathcal{L}}$ and norm $\|v\|_{\mathcal{L}} = \sqrt{\langle v, v\rangle_{\mathcal{L}}}$. The Lorentz-orthogonal projection of $u \in \mathbb{R}^{1, n}$ onto $T_x \mathbb{H}^n$ is

$$\operatorname{proj}_x(u) = u + \langle x, u\rangle_{\mathcal{L}}\, x.$$

2. *Exponential and logarithmic maps:* For $v \in T_x \mathbb{H}^n$, set $\exp_x(0) = x$ and for $v \ne 0$,

$$\exp_x(v) = \cosh(\|v\|_{\mathcal{L}})\, x + \sinh(\|v\|_{\mathcal{L}})\, \frac{v}{\|v\|_{\mathcal{L}}} \in \mathbb{H}^n.$$

For $y \in \mathbb{H}^n$, set $\log_x(x) = 0$ and for $y \ne x$ (so $\alpha = -\langle x, y\rangle_{\mathcal{L}} > 1$ and $\alpha^2 - 1 > 0$),

$$\log_x(y) = \frac{\operatorname{arcosh}(\alpha)}{\sqrt{\alpha^2 - 1}}\, (y - \alpha x) \in T_x \mathbb{H}^n.$$

3. *Parallel transport:* For $x, y \in \mathbb{H}^n$ (with $\alpha = -\langle x, y\rangle_{\mathcal{L}} \ge 1$) and $v \in T_x \mathbb{H}^n$, parallel transport along the unique minimizing geodesic from $x$ to $y$ (algebraically rewriting Equation (15) in Appendix A.2 of Chami et al., arXiv:1910.12933v1, in terms of $\alpha$) is the linear isometry

$$\mathrm{PT}_{x \to y}(v) = v + \frac{\langle y, v\rangle_{\mathcal{L}}}{1 + \alpha}\, (x + y) \in T_y \mathbb{H}^n.$$

## Depends on

- [Lorentzian space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/minkowski-space-and-causal-cones/minkowski.md)
- [The hyperboloid model of hyperbolic `n`-space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [The Poincaré ball is isometric to the hyperboloid](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)

## Proof depends on

- [The hyperboloid model of hyperbolic `n`-space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [The hyperboloid is a geodesic metric space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/geodesic-lines-and-tangents/is-geodesic-space.md)

## Sources

- M. Nickel and D. Kiela, [Learning continuous hierarchies in the Lorentz model of hyperbolic geometry](https://proceedings.mlr.press/v80/nickel18a.html), *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80, 2018, 3779–3788, §2–§3 (tangent projection and exponential map, Eq. (9)).
- I. Chami, Z. Ying, C. Ré, and J. Leskovec, [Hyperbolic graph convolutional neural networks](https://proceedings.neurips.cc/paper/2019/hash/0415740eaa4d9decbc8da001d3fd805f-Abstract.html), *Advances in Neural Information Processing Systems (NeurIPS 2019)* 32 (2019), 4869–4880, §3, Proposition 3.2 (exponential and logarithmic maps) and Appendix A.2, Equation (15) of [arXiv:1910.12933v1](https://arxiv.org/abs/1910.12933v1) (parallel transport).
- J. G. Ratcliffe, [*Foundations of Hyperbolic Manifolds*](https://doi.org/10.1007/978-3-030-31597-9), 3rd ed., Graduate Texts in Mathematics 149, Springer, 2019, Chapter 3, §3.2.
