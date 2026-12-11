# Sarkar's low-distortion tree embedding theorem in the hyperbolic plane

Every finite unweighted or positively weighted tree embeds into the hyperbolic plane $\mathbb{H}^2$ with multiplicative distortion at most $1 + \varepsilon$ for any prescribed $\varepsilon > 0$.

Let $T = (V, E, w)$ be a finite connected tree with $|V| \ge 2$, positive edge weights $w(e) > 0$, maximum vertex degree $\Delta$, and shortest-path metric $d_T$. Fix any distortion tolerance $\varepsilon > 0$.

**Construction and guarantee (Sarkar, Sections 4–5 and Theorem 5).** Work in the standard hyperbolic plane $\mathbb{H}^2$ of constant curvature $-1$ (so the angle of parallelism satisfies $\tan(\Pi(d)/2) = e^{-d}$, corresponding to $k = 1$ in Sarkar's notation; realized in the [Poincaré disk](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)). Choose a vertex angle budget $0 < \mu(v) < 2\pi / \deg(v)$ at each vertex $v \in V$, set $\alpha_{uv} = \min(\mu(u), \mu(v))$ and $L(uv) = -2\ln\tan(\alpha_{uv} / 2)$ for each edge $e = \{u, v\} \in E$, and let $\eta_{\max} = \max_{e \in E} L(e) / w(e)$ (Sarkar, Section 4). Choose a cone separation angle $0 < \beta < \pi / \Delta$ with cones of angle $\alpha = 2\pi / \Delta - 2\beta$, and put $\nu = -2\ln\tan(\beta / 2)$ (Sarkar, Lemma 4). Embed $T$ top-down from a root with each child in its own cone at its parent, adjacent cones $\beta$-separated, and every edge $e$ of hyperbolic length $\tau\, w(e)$, where the common scale factor satisfies $\tau \ge \eta_{\max}$ and $\tau\, w(e) > \nu(1 + \varepsilon) / \varepsilon$ for every edge $e \in E$. Then every pair of vertices $u, v \in V$ satisfies

$$\frac{\tau}{1 + \varepsilon}\, d_T(u, v) \le d_{\mathbb{H}^2}\bigl(f(u), f(v)\bigr) \le \tau\, d_T(u, v),$$

and hence the embedding $f \colon (V, d_T) \to \mathbb{H}^2$ has [multiplicative distortion](metric-distortion-of-tree-embeddings.md) at most $1 + \varepsilon$; the displayed inequality is the [distortion at most](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/distortion-at-most.md) condition with $D = 1 + \varepsilon$ and scale $r = \tau / (1 + \varepsilon)$.

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)
- [Distortion At Most](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/distortion-at-most.md)

## Proof depends on

- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)
- [The Poincaré ball is isometric to the hyperboloid](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)
- [Multiplicative distortion of finite tree embeddings in the hyperbolic plane](metric-distortion-of-tree-embeddings.md)

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, Section 4, Lemma 4, Section 5, and Theorem 5 (pp. 364–365).
