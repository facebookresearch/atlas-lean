# Retraction-based Riemannian gradient descent and iteration complexity

For an $L$-retraction-smooth objective bounded below on a Riemannian manifold, constant-step retraction gradient descent $x_{k+1} = R_{x_k}(-\eta \operatorname{grad} f(x_k))$ with $\eta = 1/L$ decreases the objective monotonically and finds an $\varepsilon$-stationary point within $O(L(f(x_0) - f_{\inf}) / \varepsilon^2)$ iterations.

Let $(M, g)$ be a smooth Riemannian manifold equipped with a global [retraction](riemannian-retraction-and-second-order-retraction.md) $R \colon TM \to M$, and let $f \in C^1(M)$ be bounded below by $f_{\inf} > -\infty$. Assume $f$ is *$L$-retraction-smooth* ($L > 0$), meaning every pullback $f \circ R_x$ satisfies

$$f\bigl(R_x(v)\bigr) \le f(x) + \langle \operatorname{grad} f(x), v\rangle_x + \frac{L}{2}\, \|v\|_x^2 \qquad \text{for all } x \in M,\; v \in T_x M.$$

Consider the retraction-based *Riemannian gradient descent (RGD)* iteration $x_{k+1} = R_{x_k}(-\eta\, \operatorname{grad} f(x_k))$ with constant step size $\eta \in (0, 2/L)$ (in particular $\eta = 1/L$). Then at every step $k \ge 0$,

$$f(x_k) - f(x_{k+1}) \ge \eta\left(1 - \frac{L\eta}{2}\right) \|\operatorname{grad} f(x_k)\|_{x_k}^2,$$

and consequently, for every horizon $T \ge 1$,

$$\min_{0 \le k < T} \|\operatorname{grad} f(x_k)\|_{x_k}^2 \le \frac{f(x_0) - f_{\inf}}{\eta(1 - L\eta/2)\, T}.$$

In particular, for $\eta = 1/L$ and any $\varepsilon > 0$, RGD achieves $\|\operatorname{grad} f(x_k)\|_{x_k} \le \varepsilon$ within at most $\lceil 2L(f(x_0) - f_{\inf}) / \varepsilon^2 \rceil$ iterations.

## Depends on

- [Retraction and second-order retraction on a Riemannian manifold](riemannian-retraction-and-second-order-retraction.md)
- [Riemannian gradient](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)

## Proof depends on

- [Retraction and second-order retraction on a Riemannian manifold](riemannian-retraction-and-second-order-retraction.md)

## Sources

- N. Boumal, [*An Introduction to Optimization on Smooth Manifolds*](https://doi.org/10.1017/9781009166164), Cambridge University Press, 2023, Chapter 4, §4.3–§4.4, Proposition 4.7 and Corollary 4.9 (under assumptions A4.1–A4.3).
- P.-A. Absil, R. Mahony, and R. Sepulchre, [*Optimization Algorithms on Matrix Manifolds*](https://doi.org/10.1515/9781400830244), Princeton University Press, 2008, Chapter 4, §4.3.
