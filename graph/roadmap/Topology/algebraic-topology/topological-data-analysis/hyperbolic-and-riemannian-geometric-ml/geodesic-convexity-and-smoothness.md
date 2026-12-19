# Geodesically convex sets, geodesically convex functions, and Riemannian L-smoothness

On a Riemannian manifold, geodesic convexity generalizes Euclidean convexity by requiring convexity along minimizing geodesic segments, while Riemannian $L$-smoothness bounds the change of the Riemannian gradient after parallel transport along geodesics.

Let $(M, g)$ be a connected complete Riemannian manifold (a [geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md) by Hopf–Rinow).

**Geodesically convex set.** A subset $A \subseteq M$ is *geodesically convex* if for every $x, y \in A$ there exists a minimizing geodesic segment $\gamma \colon [0, 1] \to M$ from $x$ to $y$ whose image lies entirely in $A$ (uniquely geodesically convex if this minimizing geodesic is unique, which holds for $A = M$ when $M$ is a Hadamard manifold such as $\mathbb{H}^n$).

**Geodesic convexity and strong convexity.** Let $A \subseteq M$ be geodesically convex and $\mu \ge 0$. A function $f \colon M \to \mathbb{R}$ is *$\mu$-strongly geodesically convex* on $A$ (simply *geodesically convex* when $\mu = 0$) if for every $x, y \in A$, every minimizing geodesic $\gamma \colon [0, 1] \to A$ of constant speed $d_M(x, y)$ joining $x = \gamma(0)$ to $y = \gamma(1)$, and every $t \in [0, 1]$,

$$f(\gamma(t)) \le (1 - t)\, f(x) + t\, f(y) - \frac{\mu}{2}\, t(1 - t)\, d_M(x, y)^2.$$

For $f \in C^1(M)$, this is equivalent to $f(y) \ge f(x) + \langle \operatorname{grad} f(x), \dot{\gamma}(0)\rangle_x + \frac{\mu}{2} d_M(x, y)^2$ along each such minimizing geodesic $\gamma$ (where $\dot{\gamma}(0) = \log_x(y)$ whenever $A$ is uniquely geodesically convex, in particular on a Hadamard manifold).

**Riemannian $L$-smoothness.** A differentiable function $f \colon M \to \mathbb{R}$ is *geodesically $L$-smooth* ($L \ge 0$) on $A$ if for every $x, y \in A$ and every minimizing geodesic $\gamma \colon [0, 1] \to A$ from $x$ to $y$ with parallel transport $\mathrm{PT}_{x \to y}$ along $\gamma$,

$$\bigl\|\operatorname{grad} f(y) - \mathrm{PT}_{x \to y}(\operatorname{grad} f(x))\bigr\|_y \le L\, d_M(x, y),$$

which implies the quadratic upper bound $f(y) \le f(x) + \langle \operatorname{grad} f(x), \dot{\gamma}(0)\rangle_x + \frac{L}{2} d_M(x, y)^2$ (with $\dot{\gamma}(0) = \log_x(y)$ on uniquely geodesically convex sets).

## Depends on

- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)
- [Riemannian gradient](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Is Riemannian Exp](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)

## Proof depends on

- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)

## Sources

- C. Udrişte, [*Convex Functions and Optimization Methods on Riemannian Manifolds*](https://doi.org/10.1007/978-94-015-8390-9), Mathematics and Its Applications 297, Springer, 1994, Chapter 3, §3.1–§3.2.
- H. Zhang and S. Sra, [First-order methods for geodesically convex optimization](https://proceedings.mlr.press/v49/zhang16b.html), *Proceedings of the 29th Annual Conference on Learning Theory (COLT 2016)*, PMLR 49, 2016, 1617–1638, §2.3, Definitions 1, 2, and 4 (minimizing-geodesic convexity, strong convexity, and $L$-smoothness).
- N. Boumal, [*An Introduction to Optimization on Smooth Manifolds*](https://doi.org/10.1017/9781009166164), Cambridge University Press, 2023, Chapter 10, Definition 10.44 (Lipschitz gradient) and Chapter 11, Definitions 11.2, 11.3, and 11.5 (where Definition 11.2 requires a connecting geodesic segment inside the set without requiring it to be minimizing).
