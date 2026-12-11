# Sarkar's low-distortion tree embedding theorem in the hyperbolic plane

Every finite unweighted or positively weighted tree embeds into the hyperbolic plane $\mathbb{H}^2$ with multiplicative distortion at most $1 + \varepsilon$ for any prescribed $\varepsilon > 0$, using a recursive polar-wedge construction whose edge scaling factor grows only logarithmically in the maximum degree.

Let $T = (V, E, w)$ be a finite connected tree with $|V| \ge 2$, maximum vertex degree $\Delta \ge 3$, positive edge weights $w(e) \in [w_{\min}, w_{\max}]$ ($w_{\min} > 0$), and shortest-path metric $d_T$. Fix any distortion tolerance $\varepsilon > 0$.

**Construction.** Root $T$ at a vertex $r \in V$, place $f(r) = 0$ at the origin of the [Poincaré disk](../../../../Geometry/metric-geometry/hyperbolic-space/poincare-ball.md) $\mathbb{B}^2$, and choose a scaling factor $\tau > 0$ satisfying

$$\tau \ge \frac{1 + \varepsilon}{\varepsilon\, w_{\min}} \cdot 2 \log\!\left(\frac{2}{\sin(\pi / \Delta)}\right) = O\!\left(\frac{1}{\varepsilon\, w_{\min}} \log \Delta\right).$$

Proceeding top-down from parent $p$ to children $c_1, \dots, c_k$ ($k \le \Delta$), apply a hyperbolic isometry mapping $f(p)$ to the origin, place the children at hyperbolic distance $\tau\, w(p, c_j)$ from the origin separated by equal angular wedges of width at least $2\pi / \Delta$ (away from the parent ray), and invert the isometry.

**Distortion guarantee.** By the [hyperbolic first law of cosines](../../../../Geometry/metric-geometry/hyperbolic-space/law-cos.md), every pair of adjacent edges meeting at angle $\theta \ge 2\pi / \Delta$ incurs additive distance error at most $2 \log(1 / \sin(\theta / 2))$ independent of edge length, so every pair of vertices $u, v \in V$ satisfies

$$\frac{\tau}{1 + \varepsilon}\, d_T(u, v) \le d_{\mathbb{H}^2}\bigl(f(u), f(v)\bigr) \le \tau\, d_T(u, v),$$

and hence the embedding $f \colon (V, d_T) \to \mathbb{H}^2$ has [multiplicative distortion](metric-distortion-of-tree-embeddings.md) at most $1 + \varepsilon$ (with unweighted case $w_{\min} = 1$).

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-space/poincare-ball.md)
- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-space/law-cos.md)
- [Multiplicative and additive metric distortion of finite tree embeddings](metric-distortion-of-tree-embeddings.md)

## Proof depends on

- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-space/law-cos.md)
- [The Poincaré ball is isometric to the hyperboloid](../../../../Geometry/metric-geometry/hyperbolic-space/isometry-equiv-hyperboloid.md)
- [Multiplicative and additive metric distortion of finite tree embeddings](metric-distortion-of-tree-embeddings.md)

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, Theorems 4 and 6 (pp. 359–363).
