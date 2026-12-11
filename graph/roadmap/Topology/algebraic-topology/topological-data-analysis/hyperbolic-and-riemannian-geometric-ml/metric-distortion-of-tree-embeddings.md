# Multiplicative and additive metric distortion of finite tree embeddings

The multiplicative distortion of an injective embedding $f \colon (X, d_X) \to (Y, d_Y)$ is the product of its expansion and contraction factors, quantifying the geometric advantage of embedding $0$-hyperbolic trees into negatively curved hyperbolic space rather than Euclidean space.

Let $(X, d_X)$ and $(Y, d_Y)$ be metric spaces with $|X| \ge 2$, and let $f \colon X \to Y$ be an injective map (in tree representation learning, $X = V(T)$ is the vertex set of a finite connected weighted tree $T$ with positive edge weights and shortest-path tree metric $d_T$, which is [$0$-hyperbolic](../../../../Geometry/metric-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)).

1. *Multiplicative (bi-Lipschitz) distortion:* Define the expansion and contraction factors

$$M_+(f) = \sup_{u \ne v} \frac{d_Y(f(u), f(v))}{d_X(u, v)}, \qquad M_-(f) = \sup_{u \ne v} \frac{d_X(u, v)}{d_Y(f(u), f(v))}.$$

The *multiplicative distortion* of $f$ is $\operatorname{dist}(f) = M_+(f)\, M_-(f) \in [1, +\infty]$. Equivalently, $\operatorname{dist}(f) \le 1 + \varepsilon$ if and only if there exists a positive scale factor $\tau > 0$ such that

$$\tau\, d_X(u, v) \le d_Y(f(u), f(v)) \le (1 + \varepsilon)\, \tau\, d_X(u, v) \qquad \text{for all } u, v \in X.$$

2. *Additive distortion:* $f$ has *additive distortion* at most $\eta \ge 0$ (at scale $\tau > 0$) if $|d_Y(f(u), f(v)) - \tau d_X(u, v)| \le \eta$ for all $u, v \in X$.

For a complete binary tree on $n$ vertices, any embedding into fixed-dimensional Euclidean space $\mathbb{R}^d$ incurs multiplicative distortion $\Omega(n^{1/d} / \log n)$ (and into arbitrary-dimensional Hilbert space, $\Omega(\sqrt{\log\log n})$ by Bourgain's lower bound), whereas $\mathbb{H}^2$ supports $(1 + \varepsilon)$-distortion embeddings for every $\varepsilon > 0$.

## Depends on

- [Gromov $\delta$-hyperbolic space](../../../../Geometry/metric-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-space/poincare-ball.md)

## Proof depends on

- [Gromov $\delta$-hyperbolic space](../../../../Geometry/metric-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, §1–§2.
