# Sarkar's low-distortion tree embedding theorem in the hyperbolic plane

Every finite unweighted or positively weighted tree embeds into the hyperbolic plane $\mathbb{H}^2$ with multiplicative distortion at most $1 + \varepsilon$ for any prescribed $\varepsilon > 0$.

Let $T = (V, E, w)$ be a finite connected tree with $|V| \ge 2$, positive edge weights $w(e) > 0$, maximum vertex degree $\Delta$, and shortest-path metric $d_T$, and fix any distortion tolerance $\varepsilon > 0$. Work in the standard hyperbolic plane $\mathbb{H}^2$ of constant curvature $-1$ (angle of parallelism $\tan(\Pi(d)/2) = e^{-d}$, i.e. $k = 1$ in Sarkar's notation; realized in the [Poincaré disk](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)).

**Existence (Sarkar, Theorem 5).** There exists an injective embedding $f \colon V \to \mathbb{H}^2$ with [multiplicative distortion](metric-distortion-of-tree-embeddings.md) at most $1 + \varepsilon$ (when $|V| = 2$, placing the two vertices at distance $w(e)$ gives an isometry with distortion $1$ and no cones are required).

**Conditional distortion guarantee for $\beta$-separated Delaunay embeddings (Sarkar, Definition 2, Lemma 4, and Theorem 5).** Suppose $|V| \ge 3$, let $0 < \beta < \pi / \Delta$ be a separation angle with $\nu = -2\ln\tan(\beta / 2)$ (Sarkar, Lemma 4), and let $f \colon V \to \mathbb{H}^2$ be a globally $\beta$-separated Delaunay embedding (in which, at every vertex $v$ of degree at least $2$, any two of the incident cones, the parent cone included, are separated by an angle strictly greater than $2\beta$, that is $\angle p\,f(v)\,q > 2\beta$ for every point $p$ of one cone and every point $q$ of the other; Sarkar, Definition 2) placing every edge $e \in E$ at hyperbolic length $\tau\, w(e)$ for a common scale factor $\tau > 0$ satisfying $\tau\, w(e) > \nu (1 + \varepsilon) / \varepsilon$ for all $e \in E$. Then every pair of vertices $u, v \in V$ satisfies

$$\frac{\tau}{1 + \varepsilon}\, d_T(u, v) \le d_{\mathbb{H}^2}\bigl(f(u), f(v)\bigr) \le \tau\, d_T(u, v),$$

and hence $f \colon (V, d_T) \to \mathbb{H}^2$ has [multiplicative distortion](metric-distortion-of-tree-embeddings.md) at most $1 + \varepsilon$; the displayed inequality is the [distortion at most](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/distortion-at-most.md) condition with $D = 1 + \varepsilon$ and scale $r = \tau / (1 + \varepsilon)$.

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)
- [Distortion At Most](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/distortion-at-most.md)

## Proof depends on

- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)
- [The Poincaré ball is isometric to the hyperboloid](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, §2, Definition 2, Lemma 4, and Theorem 5 (pp. 358–365).
