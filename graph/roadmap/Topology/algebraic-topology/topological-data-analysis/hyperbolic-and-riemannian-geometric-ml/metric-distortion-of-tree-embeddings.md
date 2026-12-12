# Multiplicative distortion of finite tree embeddings in the hyperbolic plane

The multiplicative distortion of an embedding of a finite weighted tree's vertex set into the hyperbolic plane is the product of its expansion and contraction factors.

Let $T$ be a finite connected tree with positive edge weights, vertex set $X = V(T)$ with $|X| \ge 2$ and shortest-path metric $d_X = d_T$, let $(Y, d_Y)$ be the hyperbolic plane $\mathbb{H}^2$, and let $f \colon X \to Y$ be an injective map; distortion is taken over all pairs of distinct vertices.

1. *Expansion and contraction factors:* Define

$$M_+(f) = \sup_{u \ne v} \frac{d_Y(f(u), f(v))}{d_X(u, v)}, \qquad M_-(f) = \sup_{u \ne v} \frac{d_X(u, v)}{d_Y(f(u), f(v))}.$$

2. *Multiplicative distortion:* The *multiplicative distortion* of $f$ is $\operatorname{dist}(f) = M_+(f)\, M_-(f)$; it equals $1$ when $f$ scales all distances by the same factor.

## Depends on

- [The Poincaré ball model](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/poincare-ball-model/poincare-ball.md)

## Proof depends on

None.

## Sources

- R. Sarkar, [Low distortion Delaunay embedding of trees in hyperbolic plane](https://doi.org/10.1007/978-3-642-25878-7_34), *Graph Drawing (GD 2011)*, Lecture Notes in Computer Science 7034, Springer, 2012, 355–366, §1–§2.
