# Sarkar's low-distortion tree embedding theorem in the hyperbolic plane

Every finite unweighted or positively weighted tree embeds into the hyperbolic plane $\mathbb{H}^2$ with multiplicative distortion at most $1 + \varepsilon$ for any prescribed $\varepsilon > 0$.

Let $T = (V, E, w)$ be a finite connected tree with $|V| \ge 2$, maximum vertex degree $\Delta \ge 3$, positive edge weights $w(e) \in [w_{\min}, w_{\max}]$ ($w_{\min} > 0$), and shortest-path metric $d_T$. Fix any distortion tolerance $\varepsilon > 0$.

**Construction and guarantee (Sarkar, Section 5 and Theorem 5).** Working in the [Poincaré disk](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md) of curvature scale $k$ ($k = 1$ for standard $\mathbb{H}^2$), let $\Delta$ be the maximum vertex degree, choose a cone separation angle $0 < \beta < \pi / \Delta$ and cones of angle $\alpha = 2\pi / \Delta - 2\beta$, and let $\nu = -2k \ln\tan(\beta / 2)$ as in Sarkar's Lemma 4. Embed $T$ top-down from a root with each child in its own cone at its parent, adjacent cones $\beta$-separated, and every edge $e$ of length $\tau\, w(e)$, where the common scale factor satisfies $\tau \ge \eta_{\max}$ (Sarkar's Section 4) and $\tau\, w(e) > \nu(1 + \varepsilon) / \varepsilon$ for every edge $e$. Then every pair of vertices $u, v \in V$ satisfies

$$\frac{\tau}{1 + \varepsilon}\, d_T(u, v) \le d_{\mathbb{H}^2}\bigl(f(u), f(v)\bigr) \le \tau\, d_T(u, v),$$

and hence the embedding $f \colon (V, d_T) \to \mathbb{H}^2$ has [multiplicative distortion](metric-distortion-of-tree-embeddings.md) at most $1 + \varepsilon$ (with unweighted case $w_{\min} = 1$).

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)

## Proof depends on

- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)
- [The Poincaré ball is isometric to the hyperboloid](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, Section 4, Lemma 4, Section 5, and Theorem 5 (pp. 364–365).
