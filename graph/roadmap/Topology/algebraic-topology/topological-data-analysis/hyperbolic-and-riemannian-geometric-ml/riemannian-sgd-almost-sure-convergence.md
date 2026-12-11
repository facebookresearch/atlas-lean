# Bonnabel's almost-sure convergence of Riemannian stochastic gradient descent

On a connected Riemannian manifold with injectivity radius uniformly bounded below, exponential-map or $C^2$-retraction Riemannian stochastic gradient descent with Robbins–Monro step sizes, compactly confined iterates, and uniformly bounded stochastic gradients converges almost surely to stationary points.

Let $(M, g)$ be a connected smooth Riemannian manifold whose injectivity radius is uniformly bounded below by $I > 0$ on $M$, and let $f(w) = \mathbb{E}_{z}[Q(w, z)]$ be a $C^3$ expectation objective with unbiased stochastic Riemannian gradient $H(z, w) = \operatorname{grad}_w Q(w, z) \in T_w M$ ($\mathbb{E}_z[H(z, w)] = \operatorname{grad} f(w)$). Let $(z_t)_{t \ge 0}$ be i.i.d. samples and let $(\gamma_t)_{t \ge 0}$ be positive deterministic step sizes satisfying the Robbins–Monro conditions

$$\sum_{t=0}^\infty \gamma_t = +\infty, \qquad \sum_{t=0}^\infty \gamma_t^2 < +\infty.$$

Consider either the exponential-map *Riemannian stochastic gradient descent (RSGD)* update $w_{t+1} = \exp_{w_t}(-\gamma_t H(z_t, w_t))$ (Bonnabel 2013, Theorem 1) or the update $w_{t+1} = R_{w_t}(-\gamma_t H(z_t, w_t))$ for a twice continuously differentiable ($C^2$) [retraction](riemannian-retraction-and-second-order-retraction.md) $R$ (Theorem 2). Suppose there exists a compact subset $K \subseteq M$ such that $w_t \in K$ for all $t \ge 0$, and suppose the stochastic gradient is uniformly bounded on $K$: there exists $A > 0$ such that

$$\|H(z, w)\|_w \le A \qquad \text{for all } w \in K \text{ and all } z.$$

Then almost surely,

$$f(w_t) \text{ converges} \qquad \text{and} \qquad \lim_{t \to \infty} \|\operatorname{grad} f(w_t)\|_{w_t} = 0,$$

generalizing Euclidean [stochastic gradient descent convergence](../../../../Analysis/convex-analysis-and-variations/gradient-descent/integral-sgd-average-sub-le.md) to smooth curved manifolds.

## Depends on

- [Retraction and second-order retraction on a Riemannian manifold](riemannian-retraction-and-second-order-retraction.md)
- [Riemannian gradient](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Injectivity Radius](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md)
- [Is Riemannian Exp](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)
- [Retraction-based Riemannian gradient descent and iteration complexity](riemannian-gradient-descent-retraction-complexity.md)
- [Convergence of stochastic gradient descent](../../../../Analysis/convex-analysis-and-variations/gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Retraction and second-order retraction on a Riemannian manifold](riemannian-retraction-and-second-order-retraction.md)
- [Retraction-based Riemannian gradient descent and iteration complexity](riemannian-gradient-descent-retraction-complexity.md)

## Sources

- S. Bonnabel, [Stochastic gradient descent on Riemannian manifolds](https://doi.org/10.1109/TAC.2013.2254619), *IEEE Transactions on Automatic Control* 58 (2013), 2217–2229, Theorems 1 and 2 (pp. 2219–2220).
